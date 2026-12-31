# Lean-kontroll av kvanteteoridokumentene

Dato: 31. desember 2026. Grunnlag: `kvanteteori-samlet.html` (Del I–IV), som inneholder rammeverksutkastet, formelnotatene, twistornotatet og Möbius-notatet. Kildene er ikke endret.

Lean 4.34.1 og Mathlib. Fil: `lean/Kvanteteori.lean`. Kompilert med `lake env lean Kvanteteori.lean`: **ingen feil og ingen `sorry`**. Alle teoremene under er bevist. `#print axioms` viser bare Leans tre standardaksiomer (`propext`, `Classical.choice`, `Quot.sound`).

## Viktig forbehold

Et Lean-bevis viser at en formel er matematisk riktig **slik den står**. Det viser ikke at den fysiske tolkningen stemmer, og ikke at rammeverket er en ny fysisk teori. Hypotesene i dokumentene (twistorrommet som bro, folding av spredning, torus, ormehull, Möbius-transport) kan ikke avgjøres med matematikk alene.

## Kontrollerte påstander

| # | Påstand (sted) | Lean-navn | Status |
|---|---|---|---|
| 1 | Bloch-vektoren til en normert ren tilstand har lengde 1 (Del III §2) | `bloch_unit` | ✅ bevist |
| 2 | Stereografisk projeksjon fra sørpolen: (r_x + i r_y)/(1 + r_z) = β/α (Del III §2, Påstand A) | `stereographic` | ✅ bevist |
| 3 | X² = Y² = Z² = I, XY = iZ, YZ = iX, ZX = iY (Del II §6) | `pauli_sq`, `pauli_XY`, `pauli_YZ`, `pauli_ZX` | ✅ bevist |
| 4 | Renheten Tr(ρ²) = (1/2)(1 + \|r\|²) (Del II §1) | `purity` | ✅ bevist |
| 5 | De to formene av den depolariserende kanalen er like, og r ↦ (1 − 4p/3) r (Del II §3) | `depol_equiv`, `depol_bloch` | ✅ bevist (for matriser med spor 1) |
| 6 | \|H⟩ = (cos π/8, sin π/8) er +1-egentilstand til H = (X+Z)/√2, ρ_H = (1/2)(I + (X+Z)/√2), og Bloch-vektoren er (1, 0, 1)/√2 (Del II §2) | `ketH_eigen`, `rhoH_formula`, `bloch_H` | ✅ bevist |
| 7 | F-retningen (1,1,1)/√3 gir en rot av z⁸ + 14z⁴ + 1 = 0; også −z_F og de konjugerte (Del I §2, Del II §2) | `F_root`, `F_root_variants` | ✅ bevist for disse fire; alle åtte er kontrollert numerisk |
| 8 | Kleins identitet (z¹² − 33z⁸ − 33z⁴ + 1)² + 108z⁴(z⁴ − 1)⁴ = (z⁸ + 14z⁴ + 1)³ | `klein_identity` | ✅ bevist (se merknad om j-invarianten) |
| 9 | E₇ har nullpunkter i stabilisatorhjørnene 0, ±1, ±i (telleren) | `E7_vertices` | ✅ bevist |
| 10 | E₇ er invariant under Clifford-generatorene S: z ↦ iz, X: z ↦ 1/z og H: z ↦ (1 − z)/(1 + z) (Del I §3, Del II §4) | `E7_invariant_S`, `E7_invariant_X`, `E7_invariant_H` | ✅ bevist (under forutsetningene z ≠ 0, z ≠ −1 og at nevneren ikke er 0, der det trengs) |
| 11 | «E₇(w) = E₇(z) hvis og bare hvis w og z ligger i samme Clifford-bane» | – | ⚠️ ikke formalisert i Lean. Numerisk: gruppen generert av X, S og H har 24 elementer, en generell bane har 24 punkter, og ligningen E₇(z) = c har 24 røtter, alle i banen. Det stemmer med påstanden, men er ikke et bevis for alle punkter. |
| 12 | X: z ↦ 1/z, S: z ↦ iz, H: z ↦ (1 − z)/(1 + z) (Del III §6) | `clifford_X`, `clifford_S`, `clifford_H` | ✅ bevist |
| 13 | Φ_{x₀} er veldefinert på CP¹, injektiv, og bildet er hele twist-sektoren (Del III §4–7, Påstand C) | `Phi_smul`, `Phi_incidence`, `Phi_injective`, `Phi_surjective` | ✅ bevist som matematikk. At dette er den riktige fysiske identifikasjonen, er fortsatt en hypotese, slik dokumentet selv sier. |
| 14 | P(φ) Z P(φ)† = Z og P(φ) X P(φ)† = cos φ X + sin φ Y (Del IV §3) | `Pg_conj_Z`, `Pg_conj_X` | ✅ bevist |
| 15 | Ekko: X P(ε) X = e^{iε} P(−ε), og P(ε)·X P(ε) X = e^{iε} I (Del IV §4) | `echo_X`, `echo_cancel` | ✅ bevist |
| 16 | U(2π) = −I og U(4π) = I for spinorrotasjonen (Del IV §2) | `Uspin_two_pi`, `Uspin_four_pi` | ✅ bevist |
| 17 | Möbius-stripen: relasjonen er en ekvivalensrelasjon, F_δ er veldefinert, én runde gir [u, −v], to runder gir identiteten (Del IV, definisjon og §2) | `mobiusSetoid`, `shift_welldefined`, `one_lap`, `two_laps` | ✅ bevist |
| 18 | Fikspunkter for F_δ: alle punkter når δ = 4πm, bare midtlinjen v = 0 når δ = 2π(2m+1), ingen ellers (Del IV §6) | `fixed_iff`, `fixed_even`, `fixed_odd`, `fixed_none` | ✅ bevist |

## Numeriske kontroller (Python)

- De åtte F-retningene (±1, ±1, ±1)/√3 gir nøyaktig røttene til z⁸ + 14z⁴ + 1.
- De 12 kantmidtpunktene (H-tilstandene) er røttene til z¹² − 33z⁸ − 33z⁴ + 1. Det gir de manglende koordinatene: z = ±(√2 − 1), ±(√2 + 1), ±i(√2 − 1), ±i(√2 + 1), (±1 ± i)/√2. For H-tilstanden i dokumentet er z = tan(π/8) = √2 − 1, og der er E₇ = 1.
- 15-til-1-formelen: p_ut/p³ går mot 35 for små p, så «≈ 35p³» stemmer. Tabellen er, som dokumentet selv sier, bare ledende orden. Eksakt: p = 0,10 gir p_ut ≈ 0,0477 (ikke 0,035); p = 0,01 gir ≈ 3,61·10⁻⁵; p = 0,001 gir ≈ 3,51·10⁻⁸. Terskelen der p_ut = p ligger ved p ≈ 0,1415.
- 5-til-1-formelen for T-tilstander: terskelen (1/2)(1 − √(3/7)) ≈ 0,17267 stemmer med fikspunktet. «Omtrent 5p²» stemmer for små p.

## Feil

Jeg fant ingen regnefeil i formlene som er kontrollert. To små merknader, ikke feil:

- Del I §2 sier at H-tilstandene ligger midt på kantene, men koordinatene er merket FORMEL MANGLER. De kan skrives ned direkte (se over), og Del II §2 gir allerede Bloch-vektoren (1, 0, 1)/√2.
- Navnet «E₇» brukes både om oktaederfunksjonen og om Lie-gruppen E₇. Del II §4 forklarer forskjellen, men i Del I §3 står bare funksjonen. Det er greit å beholde forklaringen i den samlede versjonen.

## Forholdet mellom j-invarianten og E₇

Dokumentet sier at de er beslektede, men ikke identiske, og at sammenhengen mangler. Kleins identitet over viser hvordan oktaederinvariantene henger sammen: kantpolynomet, hjørnepolynomet og flatepolynomet. Den modulære j-invarianten er en funksjon av τ i det øvre halvplanet, mens E₇ er en funksjon på Riemann-sfæren. En kobling krever en valgt avbildning τ ↦ z(τ), som dokumentet selv påpeker. Dette er et åpent definisjonshull, ikke en motsigelse.

## Det som ikke kan formaliseres, og hvorfor

**Fysiske hypoteser (kan ikke bevises matematisk):**
- At projeksjonen med E₇ aktivt «folder» og reduserer spredningen (Del I §3). Begrepet er ikke definert, så det finnes ingen påstand å bevise ennå.
- At Φ_{x₀} er den riktige fysiske identifikasjonen av en qubit med en twistor, og hva x₀ betyr for en qubit (Del III).
- Toroidal struktur for lysbaner (Del I §5), mikroskopiske ormehull holdt åpne av twistor-geometri (Del I §6), og at koherente feil skyldes transport på en Möbius-stripe (Del IV §4).
- At rammeverket gir en målbar signatur som avviker fra standard kvantemekanikk (Del I §7). Ingen signatur er utledet.

**For vagt eller udefinert:**
- Modellen for hvordan en koherent feil ε forskyver z, og avstandsmålet på sfæren.
- Spredningsmålet for skyen av støyfulle tilstander.
- Hvordan blandede tilstander skal beskrives på eller ved Riemann-sfæren.
- Parametriseringen av torusen og avbildningen fra Riemann-sfæren til torusen.
- Ormehullets «åpenhet».

**Ikke gjort i Lean, men kontrollert på annen måte:** destillasjonsformlene for 15-til-1 og 5-til-1 (numerisk), og «hvis og bare hvis»-delen av E₇-påstanden (numerisk for et generelt punkt). Infideliteten sin²(ε/2) er kontrollert numerisk, ikke i Lean.

## Forslag før kontrolløren svarer

1. Skriv inn koordinatene for H-tilstandene (kantmidtpunktene) og velg et spredningsmål, for eksempel variansen i den sfæriske avstanden 2·arctan\|(z − z₀)/(1 + z̄₀ z)\|.
2. Definer «foldingen» presist, for eksempel som bildet av skyen under E₇, og regn ut om spredningen i E₇-verdien er mindre enn i z. Uten en definisjon kan hypotesen verken bevises eller motbevises.
3. Oppgi den eksakte 15-til-1-verdien ved siden av 35p³ når p er rundt 0,1, slik dokumentet allerede antyder.
4. Si eksplisitt hva x₀ skal være for en qubit, eller kall det et vilkårlig referansepunkt uten fysisk betydning.
