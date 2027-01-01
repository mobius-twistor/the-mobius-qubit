# The Möbius Qubit

**Folding quantum errors with twistors and E₇ – machine-checked in Lean.**

A conceptual working draft on twistor-based quantum error correction: qubit states on the Riemann sphere, Klein's octahedral invariant E₇(z) under the projective single-qubit Clifford group, a twistor map from CP¹ onto incidence lines, and coherent errors modeled as transport around a Möbius strip.

### Documents

- **English (v2, revised 1 Jan 2027):** [`dokument/the-mobius-qubit-en.pdf`](dokument/the-mobius-qubit-en.pdf) ([HTML](dokument/the-mobius-qubit-en.html) · [TXT](dokument/the-mobius-qubit-en.txt)) — *The Möbius Qubit: Folding quantum errors with twistors and E₇*
- **Norwegian (v2, revised 1 Jan 2027):** [`dokument/kvanteteori-samlet-v2.pdf`](dokument/kvanteteori-samlet-v2.pdf) ([HTML](dokument/kvanteteori-samlet-v2.html) · [TXT](dokument/kvanteteori-samlet-v2.txt))
- **Norwegian (v1, original 28 Dec 2026 compilation):** [`dokument/kvanteteori-samlet.pdf`](dokument/kvanteteori-samlet.pdf) ([HTML](dokument/kvanteteori-samlet.html) · [TXT](dokument/kvanteteori-samlet.txt))
- **Lean 4 formalization & report:** [`lean/Kvanteteori.lean`](lean/Kvanteteori.lean) · [`lean/rapport.md`](lean/rapport.md) · [`lean/numerikk.py`](lean/numerikk.py) · [`lean/numerikk2.py`](lean/numerikk2.py)

### Revisions (1 January 2027)

Based on the Lean 4 formalization and numerical checks in `lean/rapport.md`:

1. Filled in all 12 H-state (magic state) stereographic coordinates on the Riemann sphere explicitly: `±(√2 − 1)`, `±(√2 + 1)`, `±i(√2 − 1)`, `±i(√2 + 1)`, and `(±1 ± i)/√2` (roots of `z¹² − 33z⁸ − 33z⁴ + 1 = 0`).
2. Added exact 15-to-1 distillation output error values alongside the leading-order `35p³` approximation: at `p = 0.10`, exact `p_out ≈ 0.0477` (not `0.035`); threshold `p ≈ 0.1415`.
3. Disambiguated Klein's octahedral function `E₇(z)` (invariant under the 24-element octahedral / projective single-qubit Clifford group) from the exceptional Lie group/algebra `E₇` directly in Part I §3, and marked the full "if and only if same Clifford orbit" characterization as numerically checked rather than formally proved for all points in Lean.

### Scope and honest framing

The Lean 4 + Mathlib file compiles with no `sorry` and only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). **Lean verifies the elementary mathematical formulas only.** All physical hypotheses in the draft (twistor space as a physical bridge, active "folding" of error spread by `E₇`, toroidal light paths, microscopic wormholes, Möbius-strip transport of coherent errors, and any deviation from standard quantum mechanics) are speculative and unproved, and are explicitly labeled as open hypotheses in the text.

---

## Twistor-basert kvantefeilretting – konseptuelt rammeverk (norsk)

Arbeidsutkast til et konseptuelt rammeverk for twistor-basert kvantefeilretting, med maskinsjekk av de sentrale matematiske formlene i Lean 4.

### Innhold

- [`dokument/the-mobius-qubit-en.pdf`](dokument/the-mobius-qubit-en.pdf) (`/ .html / .txt`) – engelsk oversettelse av den reviderte versjonen (1. januar 2027)
- [`dokument/kvanteteori-samlet-v2.pdf`](dokument/kvanteteori-samlet-v2.pdf) (`/ .html / .txt`) – revidert norsk arbeidsutkast (1. januar 2027): fylt inn alle 12 H-tilstandskoordinater, lagt til eksakt 15-til-1-feil (`≈ 0,0477` ved `p = 0,10` mot ledende orden `0,035`), presisert skillet mellom oktaederfunksjonen `E₇(z)` og Lie-gruppen `E₇` i Del I §3, og markert «hvis og bare hvis»-påstanden for Clifford-baner som numerisk kontrollert
- [`dokument/kvanteteori-samlet.pdf`](dokument/kvanteteori-samlet.pdf) (`/ .html / .txt`) – opprinnelig norsk sammenstilling fra 28. desember 2026 (v1, beholdt uendret)
- [`lean/Kvanteteori.lean`](lean/Kvanteteori.lean) – formalisering av de elementære formlene (Lean 4.34.1 + Mathlib)
- [`lean/rapport.md`](lean/rapport.md) – rapport over hva som er bevist, hva som bare er sjekket numerisk, og hva som ikke kan formaliseres
- `lean/numerikk*.py` – numeriske kontroller

### Status

Lean-fila kompilerer uten feil og uten `sorry`, og `#print axioms` viser bare Leans standardaksiomer (`propext`, `Classical.choice`, `Quot.sound`).

Et Lean-bevis viser bare at de elementære formlene er matematisk riktige slik de er skrevet. De spekulative fysiske hypotesene i rammeverket er ikke bevist og er merket som åpne hypoteser i dokumentet.

### Bygg

```
cd lean
lake exe cache get
lake env lean Kvanteteori.lean
```

### Lisens

CC BY 4.0 for dokumentet, Apache 2.0 for koden.
