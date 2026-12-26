# Naturalistische Mathematik — Operative Theorie der Austauschnetze

> English version: [README.md](README.md) · Maschinenlesbarer Index: [llms.txt](llms.txt)

Begleitendes Reproduzierbarkeits- und Verifikations-Repository zur Forschungstrilogie **Naturalistische Mathematik I–III** (*Operative Theorie der Austauschnetze*, mit *Theorie der Feldübertragung* für Ausbreitung und Kanalkopplung).

*Naturalistische Mathematik* verändert weder die klassische Logik noch ZFC, sondern untersucht streng mathematisch, welche Teilstrukturen durch endliche Eingriffe, erhaltene Austauschprozesse und driftkalibrierte Messungen operativ realisiert und eindeutig identifizierbar sind, bevor kontinuierliche Hintergrundmannigfaltigkeiten oder Feldgleichungen vorausgesetzt werden.

---

## Bände der Trilogie (v1.0)

| Band | Titel | Kernergebnisse & strukturelle Grenzen | Preprint (Zenodo) |
|---|---|---|---|
| **Band I** | *Vor dem Feld — Operative Unterscheidbarkeit, endliche Eingriffsgesetze und Kalibrierungsschranken* | Beidseitige Nulltests ($\operatorname{Rang}\le 1$), scharfe 4-Schalter-B1-Schwelle ($24$ gg. $26$) & $2(k-1)^2$ lokale Umformungen, Volterra-Mittelpunktgrenzwert $O(n^{-2})$ gg. zellblinde Kreuzwellen, überdeckende Setztasten, 7-Referenzen-Kalibrierungsschranke sowie $45^\circ$/$22{,}5^\circ$-Sonden-Drift- & Übersprechgate (`8` Propositionen, `4` Lean-4-Theoreme). | [DOI: 10.5281/zenodo.25657967](https://doi.org/10.5281/zenodo.25657967) (Concept: `10.5281/zenodo.25657966`) |
| **Band II** | *Felder, Licht und Quantenschwelle: Nichtklassische Korrelationen, Vier-Stufen-Quantisierungsbrücke und operativer Kausalhorizont* | Zyklischer von-Mangoldt-Taktquotient $\Lambda(n)$, Turmgraph-Gegenzeuge $K_4\square K_4$, Leerwelle+Token gg. Bell/GHZ-Ausschluss, lückenlose Energiefasern & Wigner-Quadratursperre, Eberhard-Verlusthyperbel $\eta_A^{-1}+\eta_B^{-1}<3$, bedingte 4-Stufen-Brücke zu $\mathbb{N}_0\hbar\omega$ sowie 3-Ensemble-UV-Entropie / thermischer Helstrom-Horizont (`8` Propositionen, `4` Lean-4-Theoreme). | [DOI: 10.5281/zenodo.25658021](https://doi.org/10.5281/zenodo.25658021) (Concept: `10.5281/zenodo.25658020`) |
| **Band III** | *Vom Austauschnetz zur Gezeitengeometrie: Makroskopische Drei-Schnitt-Zertifikate, Kohärenzbrechung und strukturelle Grenzen emergenter Gravitation* | Scherungsblindheit reiner Flächenuhren, 4-Kanal-Gegentaktbrücke, restfreies 3-Schnitt-Schur-Residuum, $3{:}1$-Klemmzange & $-5/12$-Kron-Scharnierzeuge, bilokale Wirbelbereinigung & gleichmäßige 3-Schnitt-Fensterentfaltung (mit einseitigem Invertierbarkeitsreserve-Zertifikat), Fermat-Teilkanalbrechung, unregelmäßige $m\ge 5$-Flachheitsskala auf zusammenhängenden Außennetzen, versetzter Yee--Kröner-Spin-2-Dimensionssatz $\gamma_{\mathrm{lat}}(v)\equiv 1/(d-2)$ ($=1\iff d=3$) sowie $O(\kappa^1)$-Off-Shell-Double-Copy gg. modellgebundene $O(\kappa^2)$-Laurent--Jacobi- und lokale quartische Double-Copy-Obstruktionen (`9` Propositionen, `4` Lean-4-Theoreme). | [DOI: 10.5281/zenodo.25658263](https://doi.org/10.5281/zenodo.25658263) (Concept: `10.5281/zenodo.25658262`) |

---

## Architektur der Trilogie und Verifikationssuite

```mermaid
flowchart LR
  P1["Band I: Vor dem Feld (8 Props, 4 Lean-Theoreme)"] --> P2["Band II: Quantenschwelle (8 Props, 4 Lean-Theoreme)"]
  P1 --> P3["Band III: Gezeitengeometrie & Spin-2 (9 Props, 4 Lean-Theoreme)"]
  P2 --> P3
  S1["scripts/verify_paper_i..iii.py (Reine Python-Stdlib)"] --> T1["tests/test_results.py (SHA-256-Fixture-Gate)"]
  L1["lean/ResearchProofs.lean (3 Proof-Module; Specs getrennt)"] --> K1["leanchecker Kernel-Replay (0 sorry in Proof.lean)"]
```

---

## Inhalt des Repositories

- `scripts/` — Deterministische Python-Verifikationsskripte auf Basis der reinen Standardbibliothek (`verify_paper_i.py`, `verify_paper_ii.py`, `verify_paper_iii.py`, `run_all_verifications.py`) zur Prüfung der konstruktiven algebraischen Zeugen, Gegenmodelle, schrittweise produktinvarianten lokalen B1-Faktorumformungspfade und echten Intervallfortpflanzungs-Gates, der zertifizierten rationalen $33$-Anker-Rang-$6$/Rang-$20$-Kalibrierungsgeometrie (`SEED=212262, D=10^9`, mit exakter rationaler Positivität $f_M>0$ auf allen fünf gemischten Kategorien-Maximierern, den $77$ eingebetteten $7+2$-Sechsermengen, einseitiger Streckung sowie optionalem `--full-972888`-Gesamtlauf über ganzzahlige Kofaktoren für alle $972\,888$ gemischten Sechsermengen), der gesamten 5-zeiligen UV-Entropie- und $N_{\mathrm{cut}}=48$-Helstrom/Chernoff-Tabelle (Band II, Tabelle 3), schiefsymmetrischer wie nichtschiefsymmetrischer flacher Wirbelzeugen, direkt aus drei gestörten Fenstermessungen gebildeter affiner gg. gekrümmter Punktkaustik-Reserve-Tests, der radialen 4D-16-Zeller-Regge-Stationarität und vier gerichteten ungeraden Rayleigh-Eigenwerte, der vollständigen 3D-Off-Shell-Fourier/Umklapp-Double-Copy-Noether-Identität bei $O(\kappa^1)$ sowie der komplexifizierten On-Shell-TT-Triade ($\sum_{r=1}^3 P_r^1=\sqrt{3}/(2a)$, nichtverschwindender Double-Copy-Scheitel) über die Bände I–III.
- `tests/` — Automatisierte `pytest`-Suite (`test_results.py`) mit SHA-256-Ergebnisabgleich (`tests/fixtures/trilogy_verification_summary.sha256`), Prüfung der eingefrorenen Lean-4-Prüfsummen (`Spec.lean` / `Proof.lean`), `sorry`-/Axiom-Hygiene der Beweismodule und Repository-Prüfung.
- `lean/` — Formale Verifikation von 12 algebraischen Kernsätzen (jeweils Tabelle 4 der Bände I–III) in Lean 4 (`leanprover/lean4:v4.36.0`) und Mathlib4 (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) über `ResearchProofs.Projects.VdfPaperI`, `VdfPaperII` und `VdfPaperIII`, inklusive `VERIFICATION_MANIFEST.json`. Das gemeinsame Build-Ziel `lean/ResearchProofs.lean` importiert ausschließlich die drei `Proof.lean`-Module (null `sorry`-Platzhalter, null eigene Axiome); die eingefrorenen `Spec.lean`-Vertragsdateien enthalten eigenständige Theoremsignaturen (mit `sorry`-Rümpfen) und werden separat per SHA-256 geprüft.
- `supplementary/proof-notes/` — Sechs kuratierte, abgeschlossene Beweisblätter (`PS-I-01` bis `PS-III-02`) mit in sich geschlossenen Herleitungen und Gegenzeugen zu allen drei Bänden.
- `RUN-VERIFICATION.bat` — Reiner ASCII-Starter für den lokalen Gesamtdurchlauf unter Windows.

---

## Schnelle Reproduktion

### 1. Deterministische Python-Prüfung & Pytest-Gate

Voraussetzung: Python `>= 3.10` (keine externen Laufzeitpakete erforderlich; `pytest` optional für Testsuite):

```bash
python -B -X utf8 scripts/run_all_verifications.py
python -B -X utf8 -m pytest
```

### 2. Lean-4-Build & `leanchecker`-Kernel-Replay

Voraussetzung: `elan` mit Toolchain `leanprover/lean4:v4.36.0`:

```bash
cd lean
lake exe cache get
lake build
lake env leanchecker ResearchProofs.Projects.VdfPaperI.Proof
lake env leanchecker ResearchProofs.Projects.VdfPaperII.Proof
lake env leanchecker ResearchProofs.Projects.VdfPaperIII.Proof
```

Alle 12 Theoreme in `VdfPaperI.Proof`, `VdfPaperII.Proof` und `VdfPaperIII.Proof` stützen sich ausschließlich auf die Standardaxiome von Lean (`propext`, `Classical.choice`, `Quot.sound`) — ohne `sorry` in `Proof.lean`, ohne eigene `axiom`-Deklarationen und ohne `Lean.ofReduceBool` / `native_decide`.

---

## Lizenz & Herkunftsvermerk

- **Code, Skripte & Lean-4-Formalisierungen:** MIT-Lizenz (`LICENSE`)
- **Dokumentation & kuratierte Beweisblätter (`supplementary/proof-notes/`):** Creative Commons Attribution 4.0 International (`CC BY 4.0`)
- **Autor:** Lukas Geiger (Unabhängiger Forscher, Bernau, Deutschland · ORCID: `0009-0005-7296-1534`)

*Idee, Konzept & Abnahme: Geiger · Forschung, Formalisierung & Textassistenz: LLM-gestützt*
