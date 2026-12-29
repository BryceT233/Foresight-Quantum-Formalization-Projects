// Parametric illustrations. All coordinates are in the SVG view box.
const { cos, sin, PI } = Math
const tau = PI * 2
const repeat = (count, fn) => Array.from({length: count}, (_, i) => fn(i)).join('')
const xy = (x, y) => x.toFixed(2) + ' ' + y.toFixed(2)
const path = (d, attrs = '') => '<path d="' + d + '" ' + attrs + '/>'
const dot = (x, y, r = 3, attrs = '') =>
  `<circle cx="${x}" cy="${y}" r="${r}" fill="currentColor" stroke="none" ${attrs}/>`
const curve = (steps, fn) => 'M' + repeat(steps + 1, i => xy(...fn(i / steps)) + ' ')
const svg = (width, height, ink, content) =>
  `<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 ${width} ${height}" fill="none"
    color="${ink}" stroke="currentColor" stroke-linejoin="round" stroke-linecap="round">${content}</svg>`

export const mark = svg(44, 44, '#4335be',
  repeat(4, i => `<ellipse cx="22" cy="22" rx="20" ry="8" stroke-width="1.8" transform="rotate(${i * 45} 22 22)"/>`) + dot(22,22,3))

// A twisted toroidal surface drawn with section curves, like a mathematical engraving.
export function orbit() {
  const section = (a, b) => {
    const twist = 1.5 * a + .6
    const u = 88 * cos(b), v = 39 * sin(b)
    const radius = 144 + u * cos(twist) - v * sin(twist)
    const z = u * sin(twist) + v * cos(twist) + 25 * sin(3 * a + .2)
    const x = radius * cos(a), y = radius * sin(a) * .56 + z * .8
    return [304 + 1.06 * x + .32 * y, 192 - .27 * x + .91 * y]
  }
  const rings = repeat(172, i => {
    const a = i * tau / 172
    return path(curve(92, t => section(a, t * tau)) + 'Z',
      `stroke-width="1.03" opacity="${(.62 + .18 * sin(a)).toFixed(2)}"`)
  })
  const background = `<defs>
    <pattern id="grid" width="17" height="17" patternUnits="userSpaceOnUse">${dot(3,3,.85)}</pattern>
    <radialGradient id="fade"><stop offset=".25" stop-color="white"/><stop offset="1" stop-color="black"/></radialGradient>
    <mask id="mask"><rect width="100%" height="100%" fill="url(#fade)"/></mask>
    </defs><rect width="100%" height="100%" fill="url(#grid)" stroke="none" mask="url(#mask)" opacity=".32"/>`
  const lines = path('M17 277L568 99 M187 360L431 29', 'opacity=".32" stroke-width=".8" stroke-dasharray="3 5"') +
    path('M86 109h14m-7 -7v14 M505 285h14m-7 -7v14 M365 342h10m-5 -5v10', 'opacity=".52"') +
    dot(93,252.5,4) + dot(501,120.6,4.5) + dot(223,311,3.5) +
    '<ellipse cx="299" cy="195" rx="277" ry="79" transform="rotate(-18 299 195)" opacity=".44" stroke-width=".85"/>'
  return svg(600,390,'#4936ce',background + lines + rings)
}

function sphere(x, y, r, angle) {
  return `<g transform="translate(${x} ${y}) rotate(${angle})">
    <circle r="${r}" stroke-width="1.3"/>
    <g opacity=".6" stroke-width=".76">` +
    repeat(7,i => {
      const t = (i - 3) * .24
      const w = r * Math.sqrt(1 - t*t)
      return `<ellipse cy="${r*t*.964}" rx="${w}" ry="${w*.266}"/>`
    }) +
    repeat(10,i => path(curve(48,t => {
      const a = tau*t, b = PI*i/10
      return [r*cos(a)*sin(b), r*(.964*sin(a) + .266*cos(a)*cos(b))]
    }))) + `</g>${path('M0 -63v126')}${dot(0,-r,3.4)}</g>`
}

const field = (ink, art) => svg(400,150,ink,
  repeat(19, i => repeat(6, j => dot(20 + i*20, 25 + j*20, .8,'opacity=".19"'))) + art)

export const teleportation = field('#3758c9',
  path('M21 98L380 52 M20 52L380 98','opacity=".44" stroke-dasharray="3 5"') +
  path('M117 75 C177 -22 223 172 283 75 M117 75 C177 172 223 -22 283 75','stroke-width="1.45"') +
  sphere(117,75,44,22) + sphere(283,75,44,-22) + dot(200,75,3.2))

export const qdrift = field('#087c70',
  repeat(21,i => path(curve(76,t => {
    const k = i / 20
    return [t*406-3, 78 + sin(t*tau*1.35 - .7 + k*3.1)* (18 + 34*sin(t*PI)) + 7*cos(t*tau*2+k)]
  }), 'opacity=".46" stroke-width=".87"')) +
  path('M0 112H50V88H88V98H128V62H173V86H205V43H246V64H282V38H320V77H363V49H400',
    'stroke-width="2.1"') +
  [[50,88],[88,98],[128,62],[173,86],[205,43],[246,64],[282,38],[320,77],[363,49]]
    .map(([x,y])=>dot(x,y,3.6)).join(''))

export const alberti = field('#bf5829',
  path('M36 75H364 M200 10V140','opacity=".55" stroke-dasharray="2 4"') +
  repeat(2, j => `<g transform="translate(${j ? 238 : 162} 75)">` +
    repeat(25,i => `<ellipse rx="79" ry="${14+i*1.66}" transform="rotate(${(j?1:-1)*(34-i*1.32)})" stroke-width=".87" opacity=".8"/>`) +
    '</g>') + dot(200,75,3.2))

const blue = '#3758c9', green = '#087c70', copper = '#bf5829'
const fine = 'stroke-width=".85" opacity=".66"'
const bold = 'stroke-width="2"'
const orbitals = (x, y, radius, count) => repeat(count, i =>
  `<ellipse cx="${x}" cy="${y}" rx="${radius}" ry="${radius * .43}"
    transform="rotate(${i * 180 / count} ${x} ${y})" ${fine}/>`)

// The register motif draws the ideal controlled gate, not a gate-count diagram.
const controls = repeat(4, i => path(`M50 ${30 + i * 30}H350`)) +
  repeat(3, i => dot(200, 30 + 30*i, 5)) +
  path('M200 30V132 M188 120h24', bold) + '<circle cx="200" cy="120" r="12" stroke-width="2"/>' +
  repeat(10, i => path(`M50 30Q${140+i*24} 75 350 120 M50 120Q${140+i*24} 75 350 30`, 'opacity=".32"'))

export const illustrations = {
  'pauli-generators': field(copper,
    path('M45 75H355 M200 10V140', 'stroke-dasharray="3 5" opacity=".6"') +
    repeat(2, j => repeat(17, i => path(curve(100, t => [
      42+316*t, 75+(j ? -1 : 1)*(54-2.5*i)*sin(tau*t)
    ]), fine))) +
    path('M121 22L279 128', bold) + dot(121,22,5) + dot(279,128,5) + dot(200,75)),
  'no-cloning': field(copper,
    orbitals(93,75,48,21) + dot(93,75,4) +
    repeat(2, j => {
      const y = j ? 109 : 41
      return repeat(9, i => path(`M141 75C199 ${48+i*7} 218 ${y} 273 ${y}`, fine)) +
        orbitals(303,y,30,11) + dot(303,y)
    }) + path('M201 28L229 122 M210 28L238 122',bold)),
  'fuchs-van-de-graaf': field(blue,
    path('M72 21V128H328 M72 21L328 128',bold) +
    repeat(18,i => path(curve(80,t => {
      const x = sin(PI*t/2), f = (i+1)/18
      return [72+256*x,128-107*(f*cos(PI*t/2)+(1-f)*(1-x))]
    }), fine)) + dot(72,21,4) + dot(328,128,4)),
  'holevo-bound': field(copper, repeat(5, i => {
    const y = 23 + i*26
    return dot(45,y,4) + repeat(6,j =>
      path(`M45 ${y}C180 ${y} 170 ${20+j*22} 355 ${i<2?42:108}`, fine))
  }) + dot(355,42,5) + dot(355,108,5) + path('M202 19V131','stroke-dasharray="4 4"')),
  'bit-flip-code': field(blue, repeat(3, i => {
    const y = 33+42*i
    return path(`M42 ${y}H358`,bold) + dot(42,y) + dot(358,y)
  }) + orbitals(150,54,39,14) + orbitals(250,96,39,14) +
    path('M189 64L211 86 M189 86L211 64',bold)),
  'data-processing': field(blue, repeat(24,i => path(curve(75,t =>
    [35+330*t,75+(i-11.5)*(4.7-3.8*t)+12*sin(t*tau+i*.19)]),fine)) +
    repeat(4,i => path(`M${84+i*76} 18v114`,'stroke-dasharray="3 4"'))),
  'strong-subadditivity': field(blue, repeat(3,i =>
    repeat(12,j => `<ellipse cx="${128+72*i}" cy="75" rx="${86-2*j}" ry="${56-1.6*j}" ${fine}/>`)
    + dot(128+72*i,75,4))),
  'channel-representations': field(blue, repeat(9,i => repeat(9,j =>
    dot(200+(i-j)*17,75+(i+j-8)*7,i===j ? 5 : 1.6+(4*i+3*j)%3))) +
    repeat(9,i => path(`M${64+17*i} ${75+7*i}l136 -56 M${64+17*i} ${75-7*i}l136 56`,fine))),
  'four-qubit-css': field(blue, repeat(4,i => {
    const x = 95 + (i%2)*210, y = 39 + Math.floor(i/2)*72
    return orbitals(x,y,28,10) + dot(x,y,4) +
      repeat(6,j => path(`M${x} ${y}Q200 ${y+5*j-12} ${400-x} ${150-y}`,fine))
  }) + path('M95 39H305V111H95Z',bold)),
  qft: field(copper, repeat(4,j => repeat(7,i => path(curve(108,t =>
    [33+t*334,29+j*31+12*sin((j+1)*t*tau+i*.24)]),fine))) +
    repeat(9,i => dot(33+i*41.75,75))),
  qpe: field(copper, repeat(11,i => path(curve(240,t => {
    const x = (t-.5)*PI
    return [26+348*t,124-(104-5*i)*(x === 0 ? 1 : sin(9*x)/(9*sin(x)))**2]
  }),fine)) + path('M26 124H374 M200 20V124',bold) + dot(200,20,4)),
  'ising-chain': field(green, path('M40 75H360',bold) +
    repeat(5,i => sphere(64+68*i,75,27,i%2 ? 150 : 30))),
  'thermal-oscillator': field(green,
    repeat(9,i => path(curve(90,t => [49+t*302,127-(95-5*i)*(2*t-1)**2]),fine)) +
    repeat(7,i => {
      const width = Math.sqrt((10+i*14)/95)*151, y = 117-14*i
      return path(`M${200-width} ${y}h${2*width}`,fine) +
        path(`M${200-width} ${y}h${88*Math.exp(-.4*i)}`,'stroke-width="4"')
    })),
  nielsen: field(blue, repeat(13, i => path(curve(50, t =>
    [61 + 278*t, 122 - 95*(1 - (1-t)**(1 + i*.27))]), fine)) +
    path('M61 122L130 59 200 39 270 30 339 27 M61 122H339V27', bold) +
    [[61,122],[130,59],[200,39],[270,30],[339,27]].map(([x,y])=>dot(x,y,4)).join('')),
  catalysis: field(blue, orbitals(121,75,52,16) + orbitals(279,75,52,16) +
    orbitals(200,75,30,9) + path('M31 75H369','stroke-dasharray="3 5"') + dot(200,75)),
  hsw: field(copper, repeat(5, i => repeat(9, j => path(curve(85, t => {
    const x = t * 400
    return [x, 126 - (103 - j*7)*Math.exp(-(((x-80-i*60)/(29+j*1.6))**2))]
  }), fine))) + path('M24 126H376') + repeat(5,i => dot(80+i*60,23))),
  'knill-laflamme': field(blue, repeat(25, i => path(curve(96, t =>
    [t*340 + 30, 75 + (i-12)*4.4*sin(PI*t)**2 + 13*sin(t*tau*2)]), fine)) +
    path('M30 75H370 M200 10V140','stroke-dasharray="3 5"') + dot(30,75,4) + dot(370,75,4)),
  subsystem: field(blue, repeat(2, j => repeat(21, i => {
    const f = i / 10 - 1
    return path(curve(45, t => {
      const a = j ? f : t*2-1, b = j ? t*2-1 : f
      return [200+100*a-60*b, 75+27*a+28*b+26*(a*a-b*b)]
    }), fine)
  }))),
  clifford: field(copper, repeat(8, i => repeat(16, j => {
    const x = 80 + j*16, y = 19 + i*16
    return (i+j*3+i*j)%7 < 2 ? dot(x,y,5) :
      path(`M${x-4} ${y-4}h8v8h-8Z`, fine)
  })) + path('M200 10v130M64 75h272', bold)),
  'multi-control': field(copper, controls),
  tomography: field(blue, sphere(200,75,54,0) +
    repeat(8,i => path(`M${48+i*4} ${33+i*9}L${324+i*4} ${54+i*9}`, fine)) +
    path('M155 120L245 30M200 75L258 75', bold) + dot(245,30) + dot(258,75)),
  trotter: field(green, repeat(20, i => path(curve(100, t => [
    200 + (101 + i*2.7)*cos(t*tau), 75 + (54-i*1.45)*sin(2*t*tau + i*.09)
  ]), fine)) + dot(200,75,4)),
  suzuki: field(green, path('M21 75H379','stroke-dasharray="3 4"') +
    repeat(5, i => repeat(13, j => path(curve(35, t => [
      40+64*(i+t), 75 + (i === 2 ? 1.6 : -1)*(38-j*2.5)*sin(t*PI)
    ]), fine))) + repeat(6,i => dot(40+64*i,75))),
}
