// Shared by DoR-ocf.typ and the generated DoR-ocf-values.typ
#let acc = rgb("#1F4E79")
#let KP = math.sans("KP")
#let tw(n) = $T arrow.t#h(-0.12em)arrow.t #n$
#let at = math.class("normal", "@")
// second line of a table row: the term with all names expanded
#let nf-status(s) = table.cell(rowspan: 2, breakable: false, s)
#let nf-line(n, t) = table.cell(colspan: n, inset: (left: 14pt, right: 6pt, top: 1.5pt, bottom: 4pt), text(size: 7pt, fill: luma(60), t))
#let L = text(fill: acc, weight: "bold")[proved]
#let E = text(fill: acc)[by hand]
#let Q = text(fill: luma(90), style: "italic")[conj.]
