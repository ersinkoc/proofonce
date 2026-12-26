import * as THREE from "three";
import { holds, indexOf, type Input, inputs, MOST, percent } from "./percent";

/** Height of 100 percent, and the depth of a row. A column is one wide. */
const TOP = 46;
const DEPTH = 0.9;
const AIR = "#d3ddeb";

const vertex = /* glsl */ `
  attribute vec3 cell;   // x, z, height
  attribute float row;
  attribute float mark;  // 1: tried
  uniform float wave, front, intro, time, fixedUp, hovered, beam;
  varying vec3 tint;
  varying float up, far, face, glow;

  const vec3 STONE = vec3(0.10, 0.17, 0.36);
  const vec3 LIGHT = vec3(0.62, 0.72, 0.90);

  void main() {
    float order = clamp(intro * 1.9 - row / ${MOST}.0 * 0.9, 0.0, 1.0);
    float grown = 1.0 - pow(1.0 - order, 3.0);
    float height = 0.7 + cell.z * grown;
    float near = exp(-pow((row - wave) / 3.2, 2.0)) * front;
    float proved = smoothstep(-0.6, 0.6, row - wave);
    height += near * 5.0;
    height += mark * 5.0;

    float apex = step(row, 0.5);
    float broken = apex * beam * (1.0 - fixedUp);
    height += broken * 190.0;

    bool here = abs(float(gl_InstanceID) - hovered) < 0.5;
    if (here) height += 1.4;

    vec3 at = position;
    at.xz *= mix(0.8, 1.6, broken);
    at.y *= height;
    at.xz += cell.xy;

    float rise = cell.z / ${TOP}.0;
    tint = mix(STONE, LIGHT, 0.25 + rise * 0.75);
    tint = mix(tint, mix(vec3(0.0, 0.10, 0.07), vec3(0.03, 0.46, 0.29), rise), proved);
    tint = mix(tint, vec3(0.90, 0.445, 0.0), mark * (1.0 - proved * 0.25));
    tint = mix(tint, vec3(0.86, 0.95, 0.88), near * 0.7);
    tint = mix(tint, vec3(0.62, 0.012, 0.055), broken);
    if (here) tint = mix(tint, vec3(1.0), 0.65);

    face = normal.y > 0.5 ? 1.0 : (abs(normal.z) > 0.5 ? 0.62 : 0.42);
    up = position.y * height;
    glow = broken;
    vec4 seen = modelViewMatrix * vec4(at, 1.0);
    far = -seen.z;
    gl_Position = projectionMatrix * seen;
  }
`;

const fragment = /* glsl */ `
  uniform vec3 air;
  varying vec3 tint;
  varying float up, far, face, glow;

  void main() {
    float light = face * mix(0.5, 1.0, smoothstep(0.0, 14.0, up));
    vec3 color = tint * mix(max(light, step(0.99, face)), 1.0, glow * 0.8);
    float fog = smoothstep(170.0, 420.0, far) * 0.9;
    fog = max(fog, glow * smoothstep(20.0, 170.0, up));
    gl_FragColor = vec4(mix(color, air, fog), 1.0);
    #include <colorspace_fragment>
  }
`;

const smooth = (x: number) => x * x * (3 - 2 * x);

export interface Listener {
  hover(input: Input | null): void;
  pick(input: Input): void;
}

/** All inputs of `percent` as columns: as high as the result, one row per total. */
export class Field {
  private renderer: THREE.WebGLRenderer;
  private scene = new THREE.Scene();
  private camera = new THREE.PerspectiveCamera(34, 1, 1, 900);
  private marks = new THREE.InstancedBufferAttribute(new Float32Array(inputs.length), 1);
  private uniforms = {
    wave: { value: MOST + 12 },
    front: { value: 0 },
    intro: { value: 0 },
    time: { value: 0 },
    fixedUp: { value: 0 },
    hovered: { value: -1 },
    beam: { value: 0 },
    air: { value: new THREE.Color(AIR) },
  };
  private pointer = new THREE.Vector2(0, 0);
  private lean = new THREE.Vector2(0, 0);
  private close = 0;
  private wanted = 0;
  private running: { from: number; length: number; step(x: number): void; done(): void } | null = null;
  private last = 0;
  private wide = true;
  private visible = true;
  private cleanup: (() => void)[] = [];

  constructor(private canvas: HTMLCanvasElement, private listener: Listener, private still: boolean) {
    this.renderer = new THREE.WebGLRenderer({ canvas, antialias: true, powerPreference: "high-performance" });
    this.renderer.setClearColor(AIR);

    const box = new THREE.BoxGeometry(1, 1, 1).translate(0, 0.5, 0);
    const geometry = new THREE.InstancedBufferGeometry();
    geometry.index = box.index;
    geometry.setAttribute("position", box.getAttribute("position"));
    geometry.setAttribute("normal", box.getAttribute("normal"));
    const cells = new Float32Array(inputs.length * 3);
    const rows = new Float32Array(inputs.length);
    inputs.forEach((input, i) => {
      const { x, z } = place(input);
      cells.set([x, z, heightOf(input)], i * 3);
      rows[i] = input.total;
    });
    geometry.setAttribute("cell", new THREE.InstancedBufferAttribute(cells, 3));
    geometry.setAttribute("row", new THREE.InstancedBufferAttribute(rows, 1));
    geometry.setAttribute("mark", this.marks);
    geometry.instanceCount = inputs.length;
    const material = new THREE.ShaderMaterial({ vertexShader: vertex, fragmentShader: fragment, uniforms: this.uniforms });
    const mesh = new THREE.Mesh(geometry, material);
    mesh.frustumCulled = false;
    this.scene.add(mesh);

    const sizes = new ResizeObserver(() => this.resize());
    sizes.observe(canvas);
    const seen = new IntersectionObserver(([e]) => {
      this.visible = e.isIntersecting;
      // Nobody sees the rest of it.
      const running = this.running;
      if (!this.visible && running) {
        this.running = null;
        running.step(1);
        running.done();
      }
      this.wake();
    });
    seen.observe(canvas);
    const on = <K extends keyof HTMLElementEventMap>(name: K, run: (e: HTMLElementEventMap[K]) => void) => {
      canvas.addEventListener(name, run);
      this.cleanup.push(() => canvas.removeEventListener(name, run));
    };
    on("pointermove", (e) => this.move(e));
    on("pointerleave", () => this.point(null));
    on("click", (e) => {
      const input = this.at(e);
      if (input) listener.pick(input);
    });
    this.cleanup.push(
      () => sizes.disconnect(),
      () => seen.disconnect(),
      () => {
        geometry.dispose();
        box.dispose();
        material.dispose();
        this.renderer.dispose();
      },
    );
    this.resize();
    this.run(2200, (x) => (this.uniforms.intro.value = x));
  }

  dispose() {
    this.renderer.setAnimationLoop(null);
    this.cleanup.forEach((f) => f());
  }

  mark(input: Input) {
    this.marks.setX(indexOf(input), 1);
    this.marks.needsUpdate = true;
    this.wake();
  }

  /** The wave goes over every row and ends at the one with a single column. */
  prove(fixed: boolean, done: () => void) {
    const u = this.uniforms;
    if (fixed) u.fixedUp.value = 0;
    else this.wanted = 0;
    const [start, end] = [MOST + 10, fixed ? -10 : -1.2];
    this.run(
      fixed ? 2100 : 3800,
      (x) => {
        const gone = fixed ? smooth(x) : x < 1 ? 1 - Math.pow(1 - x, 1.7) : 1;
        u.wave.value = start + (end - start) * gone;
        u.front.value = Math.min(1, x * 12) * (fixed ? 1 : Math.min(1, (1 - x) * 7));
        if (fixed) u.fixedUp.value = Math.max(0, x * 5 - 4);
      },
      () => {
        if (fixed) {
          this.wanted = 0;
          return done();
        }
        this.wanted = 1;
        done();
        this.run(700, (x) => (u.beam.value = 1 - Math.pow(1 - x, 3)));
      },
    );
  }

  reset() {
    this.marks.array.fill(0);
    this.marks.needsUpdate = true;
    const u = this.uniforms;
    u.wave.value = MOST + 12;
    u.front.value = u.beam.value = u.fixedUp.value = 0;
    this.wanted = 0;
    this.running = null;
    this.wake();
  }

  private run(length: number, step: (x: number) => void, done = () => {}) {
    if (this.still || !this.visible) {
      step(1);
      done();
      return this.wake();
    }
    this.running = { from: performance.now(), length, step, done };
    this.wake();
  }

  private wake() {
    this.renderer.setAnimationLoop(this.visible ? (now) => this.frame(now) : null);
  }

  private frame(now: number) {
    const passed = Math.min(0.05, (now - this.last) / 1000);
    this.last = now;
    const running = this.running;
    if (running) {
      const x = Math.min(1, Math.max(0, (now - running.from) / running.length));
      running.step(x);
      if (x === 1) {
        if (this.running === running) this.running = null;
        running.done();
      }
    }
    const pull = this.still ? 1 : 1 - Math.exp(-passed * 2.4);
    this.lean.lerp(this.pointer, pull);
    this.close += (this.wanted - this.close) * pull;
    this.look(this.still ? 0 : now / 1000);
    this.renderer.render(this.scene, this.camera);
    // Nothing moves by itself for those who do not want it.
    if (this.still) this.renderer.setAnimationLoop(null);
  }

  private look(time: number) {
    const c = smooth(this.close);
    const turn = 0.5 + Math.sin(time * 0.13) * 0.07 + this.lean.x * 0.12 - c * 0.2;
    const away = (this.wide ? 186 : 235) - c * 62;
    const lift = (this.wide ? 84 : 112) - this.lean.y * 9 - c * 34;
    const centre = new THREE.Vector3(0, 12 + c * 8, 66 - c * 34).multiply(new THREE.Vector3(1, 1, -1));
    this.camera.position.set(Math.sin(turn) * away, lift, centre.z + Math.cos(turn) * away);
    this.camera.lookAt(centre);
  }

  private resize() {
    const { clientWidth: w, clientHeight: h } = this.canvas;
    if (!w || !h) return;
    this.wide = w >= 1024;
    this.renderer.setPixelRatio(Math.min(devicePixelRatio, 2));
    this.renderer.setSize(w, h, false);
    this.camera.aspect = w / h;
    // The words are on the left, or above on a small screen.
    if (this.wide) this.camera.setViewOffset(w, h, -w * (w > 1600 ? 0.215 : 0.18), 0, w, h);
    else this.camera.setViewOffset(w, h, w * 0.1, -h * 0.04, w, h);
    this.camera.updateProjectionMatrix();
    this.wake();
  }

  private move(e: PointerEvent) {
    const { width, height } = this.canvas.getBoundingClientRect();
    if (e.pointerType === "mouse") this.pointer.set((e.offsetX / width) * 2 - 1, 1 - (e.offsetY / height) * 2);
    this.point(this.at(e));
  }

  private point(input: Input | null) {
    const i = input ? indexOf(input) : -1;
    if (this.uniforms.hovered.value === i) return;
    this.uniforms.hovered.value = i;
    this.canvas.style.cursor = input ? "crosshair" : "";
    this.listener.hover(input);
    this.wake();
  }

  /** The column under the pointer: goes along the line of sight until it is inside of one. */
  private at(e: MouseEvent): Input | null {
    const { width, height } = this.canvas.getBoundingClientRect();
    const ray = new THREE.Raycaster();
    ray.setFromCamera(new THREE.Vector2((e.offsetX / width) * 2 - 1, 1 - (e.offsetY / height) * 2), this.camera);
    const { origin, direction } = ray.ray;
    if (direction.y >= 0) return null;
    const p = origin.clone().addScaledVector(direction, Math.max(0, (origin.y - TOP - 3) / -direction.y));
    for (let n = 0; n < 2000 && p.y > 0; n++, p.addScaledVector(direction, 0.25)) {
      const total = Math.round(-p.z / DEPTH);
      const used = Math.round(total / 2 - p.x);
      if (total < 0 || total > MOST || used < 0 || used > total) continue;
      if (p.y <= heightOf({ used, total }) + 0.7) return { used, total };
    }
    return null;
  }
}

const place = ({ used, total }: Input) => ({ x: total / 2 - used, z: -total * DEPTH });

function heightOf({ used, total }: Input): number {
  const result = percent(used, total);
  // Where there is no result, nothing can be seen of it until it is proved.
  return holds(result) ? (used / total) * TOP : 0;
}
