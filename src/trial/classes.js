// Which class of Tailwind takes which other one out when `twMerge` puts them together.
// Where that depends on the project, as for `text-(--x)`, a class counts for all that it
// may be, so that nothing is said to win for sure that may not.
const __tailwind = (() => {
  const words = s => s.split(" ");
  // Words that are a whole class.
  const EXACT = new Map();
  for (const [group, all, over] of [
    ["display", "block inline-block inline flex inline-flex table inline-table table-caption table-cell table-column table-column-group table-footer-group table-header-group table-row-group table-row flow-root grid inline-grid contents list-item hidden"],
    ["position", "static fixed absolute relative sticky"], ["visibility", "visible invisible collapse"], ["isolation", "isolate isolation-auto"], ["wrap", "flex-wrap flex-nowrap flex-wrap-reverse"],
    ["direction", "flex-row flex-col flex-row-reverse flex-col-reverse"], ["smoothing", "antialiased subpixel-antialiased"], ["style", "italic not-italic"], ["underline", "underline overline line-through no-underline"],
    ["case", "uppercase lowercase capitalize normal-case"], ["ellipsis", "truncate text-ellipsis text-clip"], ["align", "text-left text-center text-right text-justify text-start text-end"], ["textwrap", "text-wrap text-nowrap text-balance text-pretty"],
    ["numbers", "normal-nums", "ordinal slashed figure spacing fraction"], ["ordinal", "ordinal", "numbers"], ["slashed", "slashed-zero", "numbers"], ["figure", "lining-nums oldstyle-nums", "numbers"], ["spacing", "proportional-nums tabular-nums", "numbers"], ["fraction", "diagonal-fractions stacked-fractions", "numbers"],
    ["tablelayout", "table-auto table-fixed"], ["boxsize", "box-border box-content"], ["boxbreak", "box-decoration-clone box-decoration-slice decoration-clone decoration-slice"], ["overflowwrap", "wrap-break-word wrap-anywhere wrap-normal"],
    ["collapse", "border-collapse border-separate"], ["listplace", "list-inside list-outside"], ["container", "container"], ["ringinset", "ring-inset"], ["spacexr", "space-x-reverse"], ["spaceyr", "space-y-reverse"], ["dividexr", "divide-x-reverse"], ["divideyr", "divide-y-reverse"],
    ["snapalign", "snap-start snap-end snap-center snap-align-none"], ["snapstop", "snap-normal snap-always"], ["snaptype", "snap-none snap-x snap-y snap-both"], ["snapstrict", "snap-mandatory snap-proximity"], ["scrollbehavior", "scroll-auto scroll-smooth"],
    ["touch", "touch-auto touch-none touch-manipulation", "touchx touchy touchz"], ["touchx", "touch-pan-x touch-pan-left touch-pan-right", "touch"], ["touchy", "touch-pan-y touch-pan-up touch-pan-down", "touch"], ["touchz", "touch-pinch-zoom", "touch"],
    ["reader", "sr-only not-sr-only", "p px py ps pe pt pr pb pl pbs pbe m mx my ms me mt mr mb ml mbs mbe w h size overflow overflow-x overflow-y position whitespace border border-x border-y border-t border-r border-b border-l border-s border-e border-bs border-be"],
    ["attachment", "bg-fixed bg-local bg-scroll"], ["bgrepeat", "bg-repeat bg-no-repeat bg-repeat-x bg-repeat-y bg-repeat-round bg-repeat-space"], ["bgsize", "bg-auto bg-cover bg-contain"], ["bgimage", "bg-none"],
    ["bgplace", "bg-center bg-top bg-bottom bg-left bg-right bg-left-top bg-left-bottom bg-right-top bg-right-bottom bg-top-left bg-top-right bg-bottom-left bg-bottom-right"],
    ["objectfit", "object-contain object-cover object-fill object-none object-scale-down"], ["transitionbehavior", "transition-normal transition-discrete"], ["transformstyle", "transform-3d transform-flat"],
    ["fontstretch", "font-stretch-condensed"], ["translate", "translate-none", "translate-x translate-y translate-z"], ["outlinestyle", "outline-none outline-hidden outline-solid outline-dashed outline-dotted outline-double"],
    ["textopacity", ""],
  ]) for (const c of words(all)) if (c) EXACT.set(c, [[group, over ? words(over) : []]]);
  // Beginnings, and what the class sets then. The longest one counts.
  const START = new Map();
  for (const line of `w h min-w max-w min-h max-h min-inline max-inline min-block max-block inline block basis order z indent tab hyphens leading tracking opacity duration ease delay animate transition cursor select resize appearance
    pointer-events will-change field-sizing scheme accent caret aspect columns break-after break-before break-inside float clear align whitespace break caption fill content justify justify-items justify-self items self place-content place-items place-self
    grid-cols grid-rows grid-flow auto-cols auto-rows col-start col-end row-start row-end gap-x gap-y space-x space-y overflow-x overflow-y overscroll-x overscroll-y bg-clip bg-origin bg-blend bg-opacity bg-position bg-size mix-blend text-opacity text-shadow border-opacity divide-opacity ring-opacity ring-offset
    placeholder-opacity placeholder outline-offset underline-offset list-image list font-stretch font-features from via to filter blur brightness contrast grayscale hue-rotate invert saturate sepia drop-shadow backdrop-filter backdrop-blur backdrop-brightness backdrop-contrast backdrop-grayscale backdrop-hue-rotate
    backdrop-invert backdrop-opacity backdrop-saturate backdrop-sepia backface perspective perspective-origin origin rotate rotate-x rotate-y rotate-z skew skew-x skew-y scale scale-x scale-y scale-z scale-3d transform translate-x translate-y translate-z zoom forced-color-adjust mask inset-shadow inset-ring scrollbar scrollbar-gutter scrollbar-thumb scrollbar-track
    @container`.trim().split(/\s+/)) START.set(line, [[line, []]]);
  for (const [start, group, over] of [
    ["size", "size", "w h"], ["grow", "grow"], ["flex-grow", "grow"], ["shrink", "shrink"], ["flex-shrink", "shrink"], ["flex", "flex", "basis grow shrink"], ["gap", "gap", "gap-x gap-y"], ["overflow", "overflow", "overflow-x overflow-y"], ["overscroll", "overscroll", "overscroll-x overscroll-y"],
    ["col", "col"], ["row", "row"], ["line-clamp", "line-clamp", "display overflow"], ["translate", "translate", "translate-x translate-y translate-none"], ["border-spacing", "border-spacing", "border-spacing-x border-spacing-y"], ["border-spacing-x", "border-spacing-x"], ["border-spacing-y", "border-spacing-y"],
    ["object", "objectplace"], ["skew", "skew", "skew-x skew-y"], ["scale", "scale", "scale-x scale-y"], ["-hue-rotate", "hue-rotate"],
    ["place-content", "place-content", "justify content"], ["place-items", "place-items", "justify-items items"], ["place-self", "place-self", "justify-self self"], ["placeholder-opacity", "placeholder"],
  ]) START.set(start, [[group, over ? words(over) : []]]);
  const SIDES = { "": words("x y t r b l s e bs be"), x: words("r l s e"), y: words("t b bs be") };
  for (const p of ["p", "m", "scroll-p", "scroll-m"]) for (const s of ["", ...SIDES[""]]) START.set(p + s, [[p + s, (SIDES[s] ?? []).map(x => p + x)]]);
  const INSET = { inset: words("inset-x inset-y start end inset-bs inset-be top right bottom left"), "inset-x": words("right left start end"), "inset-y": words("top bottom inset-bs inset-be"), top: [], right: [], bottom: [], left: [], start: [], end: [], "inset-bs": [], "inset-be": [] };
  for (const [k, over] of Object.entries(INSET)) START.set(k, [[k, over]]);
  START.set("inset-s", [["start", []]]); START.set("inset-e", [["end", []]]);
  const CORNERS = { "": words("s e t r b l ss se ee es tl tr br bl"), s: ["ss", "es"], e: ["se", "ee"], t: ["tl", "tr"], r: ["tr", "br"], b: ["br", "bl"], l: ["tl", "bl"] };
  for (const s of ["", ...CORNERS[""]]) START.set("rounded" + (s && "-" + s), [["rounded-" + s, (CORNERS[s] ?? []).map(x => "rounded-" + x)]]);
  // Width, style or color, by what comes after the name.
  const LINE = /^(solid|dashed|dotted|double|wavy|hidden|none)$/, SIZE = /^(\d|px$|auto$|from-font$|\[(length:|percentage:|number:)?[\d.-]|\((length|percentage|number):|\[length:)/, OPEN = /^[[(]/, COLOR = /^[[(](color:|#|rgb|hsl|oklch|lab|lch|oklab|hwb|color-mix)/;
  const three = (rest, size, line, color) => rest === "" || rest[0] === "/" ? [size] : LINE.test(rest) ? [line] : COLOR.test(rest) ? [color] : SIZE.test(rest) ? [size] : OPEN.test(rest) ? [size, line, color] : [color];
  const sided = (kind, s, over) => [kind + (s && "-" + s), over.map(x => `${kind}-${x}`)];
  // Classes that one version of the package knows and another one takes for a color.
  const ALSO = [[/^text-(opacity|shadow)/, "textcolor"], [/^bg-(opacity|position|size|gradient|linear|radial|conic)/, "bgcolor"], [/^border-(opacity|bs|be)/, "bordercolor"], [/^divide-opacity/, "dividecolor"], [/^ring-opacity/, "ringcolor"], [/^(box-)?decoration-(slice|clone)$/, "decorationcolor"], [/^font-(stretch|features)/, "family"], [/^outline-hidden$/, "outlinecolor"], [/^outline(-(none|dashed|dotted|double|solid|hidden))?$/, "outlinewidth"]];
  const groups = name => {
    const all = known(name), more = ALSO.filter(a => a[0].test(name)).map(a => [a[1], a[1] === "bordercolor" ? SIDES[""].map(s => "bordercolor-" + s) : []]);
    return more.length ? [...all, ...more] : all;
  };
  function known(name) {
    if (EXACT.has(name)) return EXACT.get(name);
    let m;
    if (name[0] === "[") return [["[" + name.slice(1).split(":")[0], []]];
    if ((m = /^border(?:-(x|y|t|r|b|l|s|e|bs|be))?(?:-(.*))?$/.exec(name)) && !/^border-(spacing|opacity)/.test(name)) {
      const s = m[1] ?? "", over = SIDES[s] ?? [];
      return three(m[2] ?? "", "border", "borderstyle", "bordercolor").map(k => k === "borderstyle" ? [k, []] : sided(k, s, over));
    }
    if (m = /^divide-([xy])(?:-|$)/.exec(name)) return [["divide-" + m[1], []]];
    if ((m = /^(divide|outline|ring|stroke|decoration|ring-offset|inset-ring)(?:-(.*))?$/.exec(name)) && !/^(divide|ring)-opacity|^outline-offset|^ring-offset$|^divide$/.test(name) && !(m[1] === "ring" && /^offset/.test(m[2] ?? ""))) return three(m[2] ?? "", m[1] + "width", m[1] + "style", m[1] + "color").map(g => [g, []]);
    if (m = /^ring-offset-(.*)$/.exec(name)) return three(m[1], "offsetwidth", "offsetstyle", "offsetcolor").map(g => [g, []]);
    if (m = /^(shadow|inset-shadow|drop-shadow|text-shadow)(?:-(.*))?$/.exec(name)) {
      const rest = m[2] ?? "", size = /^$|^\/|^(none|inner|initial|2xs|xs|sm|md|lg|\d*xl)(\/|$)/.test(rest);
      return (OPEN.test(rest) && !COLOR.test(rest) ? ["", "color"] : size ? [""] : ["color"]).map(k => [m[1] + k, []]);
    }
    if ((m = /^text-(.*)$/.exec(name)) && !/^text-(opacity|shadow)/.test(name)) {
      const size = /^(xs|sm|base|lg|\d*xl)(\/|$)/.test(m[1]), rest = m[1];
      const kinds = size || /^[[(](length|percentage|number|absolute-size|relative-size):|^\[[\d.-]/.test(rest) ? ["text"] : OPEN.test(rest) && !COLOR.test(rest) ? ["text", "textcolor"] : ["textcolor"];
      return kinds.map(k => [k, k === "text" ? ["leading"] : []]);
    }
    if ((m = /^font-(.*)$/.exec(name)) && !/^font-(stretch|features)/.test(name)) {
      const rest = m[1], weight = /^(thin|extralight|light|normal|medium|semibold|bold|extrabold|black)$|^\[\d/.test(rest);
      return (weight ? ["weight"] : /^(sans|serif|mono)$|^[[(]family-name:/.test(rest) ? ["family"] : ["weight", "family"]).map(g => [g, []]);
    }
    if ((m = /^bg-(.*)$/.exec(name)) && !/^bg-(clip|origin|blend|opacity|position|size)-/.test(name)) {
      const rest = m[1];
      return (/^(gradient-to|linear|radial|conic)(-|$|\/)/.test(rest) || /^[[(](image|url):|^\[(url|linear|radial|conic|repeating)/.test(rest) ? ["bgimage"] : COLOR.test(rest) ? ["bgcolor"] : OPEN.test(rest) ? ["bgimage", "bgcolor", "bgplace", "bgsize"] : ["bgcolor"]).map(g => [g, []]);
    }
    if (/^bg-position-/.test(name)) return [["bgplace", []]];
    if (/^bg-size-/.test(name)) return [["bgsize", []]];
    if (/^(from|via|to)-/.test(name)) return (/^\w+-(\d|\[\d)/.test(name) ? ["place"] : OPEN.test(name.slice(name.indexOf("-") + 1)) ? ["place", "color"] : ["color"]).map(k => [name.split("-")[0] + k, []]);
    if (/^content-(none$|[[(])/.test(name)) return [["contenttext", []]];
    if (/^list-(?!image)/.test(name)) return [["listtype", []]];
    for (let at = name.length; at > 0; at = name.lastIndexOf("-", at - 1)) {
      const found = START.get(name.slice(0, at).replace(/\/.*/, ""));
      if (found) return found;
    }
    return [];
  }
  const parts = c => {
    const when = [];
    let deep = 0, at = 0;
    for (let i = 0; i < c.length; i++) if ("[(".includes(c[i])) deep++; else if ("])".includes(c[i])) deep--; else if (c[i] === ":" && !deep) { when.push(c.slice(at, i)); at = i + 1; }
    return [when, c.slice(at)];
  };
  // States that can stand in any order.
  const FREE = /^(hover|focus|focus-visible|focus-within|active|disabled|visited|checked|first|last|odd|even|empty|dark|sm|md|lg|xl|2xl|print|motion-safe|motion-reduce)$/;
  return {
    of(c) {
      const [when, rest] = parts(c), strong = rest[0] === "!" || rest.at(-1) === "!";
      return { when: when.sort().join(":") + (strong ? "!" : ""), groups: groups(rest.replace(/^!|!$/g, "").replace(/^-(?!hue)/, "")) };
    },
    // Whether the second one takes the first one out, as far as that can be known.
    takes: (first, second) => first.when === second.when && second.groups.some(([g, over]) => first.groups.some(([f]) => f === g || over.includes(f))),
    // The same for classes that say the same.
    plain(c) {
      const [when, rest] = parts(c);
      return when.length > 1 && when.every(w => FREE.test(w)) ? [...when.sort(), rest].join(":") : c;
    },
  };
})();
