# The Möbius Qubit

**Folding quantum errors with twistors and E₇ – machine-checked in Lean.**

A conceptual framework for twistor-based quantum error correction: qubit states on the Riemann sphere, the octahedral (Klein) invariant E₇ under the Clifford group, a twistor map from CP¹ onto incidence lines, and coherent errors as transport around a Möbius strip. The core mathematics (17 claim groups) compiles in Lean 4 + Mathlib with no `sorry` and only standard axioms. The physical hypotheses are clearly marked as open.

*The documents are written in Norwegian (bokmål); an English summary is above.*

---

## Twistor-basert kvantefeilretting – konseptuelt rammeverk

Arbeidsutkast til et konseptuelt rammeverk for twistor-basert kvantefeilretting, med maskinsjekk av de sentrale matematiske formlene i Lean 4.

## Innhold

- `dokument/kvanteteori-samlet.pdf` – samlet arbeidsutkast (17 sider)
- `dokument/kvanteteori-samlet.html` / `.txt` – samme dokument som tekst
- `lean/Kvanteteori.lean` – formalisering av de sentrale formlene (Lean 4.34.1 + Mathlib)
- `lean/rapport.md` – rapport over hva som er bevist, hva som bare er sjekket numerisk, og hva som ikke kan formaliseres
- `lean/numerikk*.py` – numeriske kontroller

## Status

Lean-fila kompilerer uten feil og uten `sorry`, og `#print axioms` viser bare Leans standardaksiomer (`propext`, `Classical.choice`, `Quot.sound`).

Et Lean-bevis viser bare at matematikken er korrekt slik den er skrevet. De fysiske hypotesene i rammeverket er ikke bevist og er merket som hypoteser i dokumentet.

## Bygg

```
cd lean
lake exe cache get
lake env lean Kvanteteori.lean
```

## Lisens

CC BY 4.0 for dokumentet, Apache 2.0 for koden.
