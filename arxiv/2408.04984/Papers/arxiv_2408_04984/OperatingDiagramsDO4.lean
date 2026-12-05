module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thamer Hmidhi, Radhouane Fekih-Salem, and
   Jérôme Harmand, "Analysis of anaerobic digestion model with two serial interconnected
   chemostats", arXiv:2408.04984 (v1, HFH-24-08-09.tex), https://arxiv.org/abs/2408.04984v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors or
   copyright holders is implied. See README.md. -/

public import Papers.arxiv_2408_04984.Regions

import Papers.arxiv_2408_04984.OperatingDiagramsDO123
import Papers.arxiv_2408_04984.OperatingDiagramsDO123Slices

/-!
# Operating Diagrams in `(D, S_1^{in})` for `r > 1 / 2`, `S_2^{in} > S_2^m` (`FigDO4`)

Formalizes Table 9 (`\label{TabRegionCondDO4}`, `HFH-24-08-09.tex`, lines 2571–2656), Proposition
5.2 (`\label{propstabstabDO1}` Item 4) for all 20 regions `\mathcal{J}_i`
(`i ∈ {0, 15, 20, 21, 22, 32..46}`), pairwise disjointness (`pairwise_disjoint_DO4`), and the
tabulated `FigDO4` slice (`r = 0.7`, `S_2^{in} = 150`, `m_1 = 0.6`), including exact curve
dominance (`\lambda_1^2 < F_{12}` on `D < D_2^m`, `F_{22} < F_{12}` on `D < D_2^*`) and full
2D plane partitioning away from the bifurcation curves (`partition_DO4_figDO4`).

## Formalization Notes

In `arXiv:2408.04984v1` (`HFH-24-08-09.tex`), Table 9 (`\label{TabRegionCondDO4}`,
lines 2571–2656) contains the following boundary typos and general-kinetics omissions relative to
Table 6:

1. **Closed lower brackets**: `\mathcal{J}_{32}, \mathcal{J}_{33}` (lines 2586–2587) print
   `[\lambda_1^1, +\infty)` and `\mathcal{J}_{46}, \mathcal{J}_{21}` (lines 2601–2602) print
   `[\lambda_1^2, F_{22})`; repaired to strict open lower bounds `\lambda_1^1 < S_1^{in}` and
   `\lambda_1^2 < S_1^{in}`, and `\mathcal{J}_{38}` (line 2615) prints `[0, ...)` instead of open
   `(D_2^m, ...)`.
2. **Upper `S_1^{in}` and `D` bounds on `\mathcal{J}_{32}`–`\mathcal{J}_{46}`, `\mathcal{J}_{20}`**:
   * `\mathcal{J}_{32}` and `\mathcal{J}_{33}` omit `S_1^{in} < \lambda_1^2` (automatic on
     `FigDO4` where `r_2 m_1 < D_1^* < D_1^m < D`, giving `\lambda_1^2 = ⊤`);
   * `\mathcal{J}_{33}` and `\mathcal{J}_{34}` omit `D_2^m < D` (automatic on `FigDO4` where
     `D_2^m < D_1^*`);
   * `\mathcal{J}_{36}` prints `(D_2^m, r_1 m_1)` instead of `(D_2^m, \min(r_1 m_1, D_1^*))`
     (on `FigDO4`, `(D_1^m, r_1 m_1)` gives `S_1^{in} ∈ (\lambda_1^1, \min(⊤, ⊤))` in
     `\mathcal{J}_{32}` rather than `\mathcal{J}_{36}`);
   * `\mathcal{J}_{37}` and `\mathcal{J}_{39}` omit `D < D_1^*` (automatic on `FigDO4` where
     `r_2 m_1 < D_1^*`), and `\mathcal{J}_{38}` prints `[0, ...)` instead of `(D_2^m, ...)`;
   * `\mathcal{J}_{40}`, `\mathcal{J}_{41}`, `\mathcal{J}_{42}`, `\mathcal{J}_{43}` omit `D < D_1^*`
     (and `\mathcal{J}_{40}`, `\mathcal{J}_{41}` omit `D < r_2 m_1`; `\mathcal{J}_{40}` omits
     `\lambda_1^2 < S_1^{in}`, `\mathcal{J}_{42}` omits `S_1^{in} < F_{12}`), automatic on
     `FigDO4` where `D_2^m < r_2 m_1 < D_1^*` and `\lambda_1^2 < F_{12}`;
   * `\mathcal{J}_{44}`–`\mathcal{J}_{46}`, `\mathcal{J}_{21}` omit `S_1^{in} < F_{12}` and
     `\mathcal{J}_{46}`, `\mathcal{J}_{21}` omit `D < D_2^*`, while `\mathcal{J}_{20}` omits
     `D < r_2 m_1` and `F_{22} < S_1^{in}` (all automatic on `FigDO4` since
     `D_2^* < D_2^m < r_2 m_1` and `F_{22} < F_{12}`).
3. **Table 6 cell repairs (`\mathcal{J}_{37}`, `\mathcal{J}_{39}`)**: `regionBehaviorJ37` and
   `regionBehaviorJ39` repair the impossible `U` entries for `\mathcal{E}_{00}^{11}` and
   `\mathcal{E}_{00}^{12}` (`Regions.lean`).
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

open Set

/-! ## 1. Explicit Region Sets of Table 9 (`\label{TabRegionCondDO4}`, `r > 1 / 2`,
`S_2^{in} > S_2^m`) -/

/-- Region `\mathcal{J}_0` of Table 9 (`\label{TabRegionCondDO4}`, `r > 1 / 2`, `S_2^m < S_2^{in}`).
-/
def regionDO4_J0 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | 1 / 2 < op.r ∧ s₂m < op.s2In ∧ D1Max op μ₂ s₂m < op.D ∧
    (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁}

/-- Region `\mathcal{J}_{32}` of Table 9 (`\label{TabRegionCondDO4}`, open `\lambda_1^1` and
`\lambda_1^2` guard). -/
def regionDO4_J32 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | 1 / 2 < op.r ∧ s₂m < op.s2In ∧ op.D ∈ Ioo (D1Max op μ₂ s₂m) (op.r₁ * m₁) ∧
    lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (op.s1In : WithTop ℝ) < lambda1Two op μ₁ m₁}

/-- Region `\mathcal{J}_{33}` of Table 9 (`\label{TabRegionCondDO4}`, open bounds with `D_2^m < D`
and `S_1^{in} < \lambda_1^2`). -/
def regionDO4_J33 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | 1 / 2 < op.r ∧ s₂m < op.s2In ∧
    op.D ∈ Ioo (max (D2Max op μ₂ s₂m) (D1Star op μ₂)) (min (op.r₁ * m₁) (D1Max op μ₂ s₂m)) ∧
    lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧ (op.s1In : WithTop ℝ) < lambda1Two op μ₁ m₁}

/-- Region `\mathcal{J}_{34}` of Table 9 (`\label{TabRegionCondDO4}`, with `D_2^m < D`). -/
def regionDO4_J34 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | 1 / 2 < op.r ∧ s₂m < op.s2In ∧
    op.D ∈ Ioo (max (D2Max op μ₂ s₂m) (D1Star op μ₂)) (D1Max op μ₂ s₂m) ∧
    (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁}

/-- Region `\mathcal{J}_{35}` of Table 9. -/
def regionDO4_J35 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | 1 / 2 < op.r ∧ s₂m < op.s2In ∧ op.D ∈ Ioo (D2Max op μ₂ s₂m) (D1Star op μ₂) ∧
    (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁}

/-- Region `\mathcal{J}_{36}` of Table 9 (`\label{TabRegionCondDO4}`, repaired `D < D_1^*`). -/
def regionDO4_J36 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | 1 / 2 < op.r ∧ s₂m < op.s2In ∧
    op.D ∈ Ioo (D2Max op μ₂ s₂m) (min (op.r₁ * m₁) (D1Star op μ₂)) ∧
    lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < min (lambda1Two op μ₁ m₁) (F12 sc op μ₁ μ₂ m₁ s₂m)}

/-- Region `\mathcal{J}_{37}` of Table 9 (`\label{TabRegionCondDO4}`, repaired `D < D_1^*`). -/
def regionDO4_J37 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | 1 / 2 < op.r ∧ s₂m < op.s2In ∧
    op.D ∈ Ioo (D2Max op μ₂ s₂m) (min (op.r₂ * m₁) (D1Star op μ₂)) ∧
    lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < F12 sc op μ₁ μ₂ m₁ s₂m}

/-- Region `\mathcal{J}_{38}` of Table 9 (`\label{TabRegionCondDO4}`, repaired `D_2^m < D`). -/
def regionDO4_J38 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | 1 / 2 < op.r ∧ s₂m < op.s2In ∧
    op.D ∈ Ioo (D2Max op μ₂ s₂m) (min (op.r₁ * m₁) (D1Star op μ₂)) ∧
    F12 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧ (op.s1In : WithTop ℝ) < lambda1Two op μ₁ m₁}

/-- Region `\mathcal{J}_{39}` of Table 9 (`\label{TabRegionCondDO4}`, repaired `D < D_1^*`). -/
def regionDO4_J39 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | 1 / 2 < op.r ∧ s₂m < op.s2In ∧
    op.D ∈ Ioo (D2Max op μ₂ s₂m) (min (op.r₂ * m₁) (D1Star op μ₂)) ∧
    max (lambda1Two op μ₁ m₁) (F12 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ)}

/-- Region `\mathcal{J}_{40}` of Table 9 (`\label{TabRegionCondDO4}`, repaired `r_2 m_1, D_1^*,
\lambda_1^2`). -/
def regionDO4_J40 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | 1 / 2 < op.r ∧ s₂m < op.s2In ∧
    op.D ∈ Ioo (D2Star op μ₂) (min (op.r₂ * m₁) (min (D1Star op μ₂) (D2Max op μ₂ s₂m))) ∧
    max (lambda1Two op μ₁ m₁) (F12 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ)}

/-- Region `\mathcal{J}_{41}` of Table 9 (`\label{TabRegionCondDO4}`, repaired `D < D_1^*`). -/
def regionDO4_J41 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | 1 / 2 < op.r ∧ s₂m < op.s2In ∧
    op.D ∈ Ioo (D2Star op μ₂) (min (op.r₂ * m₁) (min (D1Star op μ₂) (D2Max op μ₂ s₂m))) ∧
    lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < F12 sc op μ₁ μ₂ m₁ s₂m}

/-- Region `\mathcal{J}_{42}` of Table 9 (`\label{TabRegionCondDO4}`, repaired `D_1^*, F_{12}`). -/
def regionDO4_J42 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | 1 / 2 < op.r ∧ s₂m < op.s2In ∧
    op.D ∈ Ioo (D2Star op μ₂) (min (op.r₁ * m₁) (min (D1Star op μ₂) (D2Max op μ₂ s₂m))) ∧
    lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < min (lambda1Two op μ₁ m₁) (F12 sc op μ₁ μ₂ m₁ s₂m)}

/-- Region `\mathcal{J}_{43}` of Table 9 (`\label{TabRegionCondDO4}`, repaired `D < D_1^*`). -/
def regionDO4_J43 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | 1 / 2 < op.r ∧ s₂m < op.s2In ∧
    op.D ∈ Ioo (D2Star op μ₂) (min (D1Star op μ₂) (D2Max op μ₂ s₂m)) ∧
    (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁}

/-- Region `\mathcal{J}_{15}` of Table 9. -/
def regionDO4_J15 (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | 1 / 2 < op.r ∧ s₂m < op.s2In ∧ op.D < D2Star op μ₂ ∧
    (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁}

/-- Region `\mathcal{J}_{44}` of Table 9 (`\label{TabRegionCondDO4}`, repaired `F_{12}`). -/
def regionDO4_J44 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | 1 / 2 < op.r ∧ s₂m < op.s2In ∧ op.D < min (op.r₁ * m₁) (D2Star op μ₂) ∧
    lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < min (lambda1Two op μ₁ m₁) (F12 sc op μ₁ μ₂ m₁ s₂m) ∧
    phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ)}

/-- Region `\mathcal{J}_{45}` of Table 9 (`\label{TabRegionCondDO4}`, repaired `F_{12}`). -/
def regionDO4_J45 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | 1 / 2 < op.r ∧ s₂m < op.s2In ∧ op.D < min (op.r₁ * m₁) (D2Star op μ₂) ∧
    lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < min (lambda1Two op μ₁ m₁) (F12 sc op μ₁ μ₂ m₁ s₂m) ∧
    (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m}

/-- Region `\mathcal{J}_{46}` of Table 9 (`\label{TabRegionCondDO4}`, repaired open `\lambda_1^2`,
`D_2^*`, and `F_{12}`). -/
def regionDO4_J46 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | 1 / 2 < op.r ∧ s₂m < op.s2In ∧ op.D < min (op.r₂ * m₁) (D2Star op μ₂) ∧
    lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < min (F12 sc op μ₁ μ₂ m₁ s₂m) (F22 sc op μ₁ μ₂ m₁ s₂m) ∧
    phi2 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ)}

/-- Region `\mathcal{J}_{21}` of Table 9 (`\label{TabRegionCondDO4}`, repaired open `\lambda_1^2`,
`D_2^*`, and `F_{12}`). -/
def regionDO4_J21 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | 1 / 2 < op.r ∧ s₂m < op.s2In ∧ op.D < min (op.r₂ * m₁) (D2Star op μ₂) ∧
    lambda1Two op μ₁ m₁ < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < min (F12 sc op μ₁ μ₂ m₁ s₂m) (F22 sc op μ₁ μ₂ m₁ s₂m) ∧
    (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m}

/-- Region `\mathcal{J}_{22}` of Table 9. -/
def regionDO4_J22 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | 1 / 2 < op.r ∧ s₂m < op.s2In ∧ op.D < min (op.r₂ * m₁) (D2Star op μ₂) ∧
    F22 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) ∧
    (op.s1In : WithTop ℝ) < F12 sc op μ₁ μ₂ m₁ s₂m}

/-- Region `\mathcal{J}_{20}` of Table 9 (`\label{TabRegionCondDO4}`, repaired `r_2 m_1` and
`F_{22}`). -/
def regionDO4_J20 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) : Set SerialOpParams :=
  {op | 1 / 2 < op.r ∧ s₂m < op.s2In ∧ op.D < min (op.r₂ * m₁) (D2Star op μ₂) ∧
    max (F12 sc op μ₁ μ₂ m₁ s₂m) (F22 sc op μ₁ μ₂ m₁ s₂m) < (op.s1In : WithTop ℝ)}

/-- Mapping from `Fin 20` onto the 20 Table 6 region indices `(0, 32..43, 15, 44..46, 21, 22, 20)`
occurring in `DO4`. -/
def regionIdxDO4 (k : Fin 20) : Fin 70 :=
  match k.val with
  | 0 => 0   | 1 => 32  | 2 => 33  | 3 => 34  | 4 => 35  | 5 => 36  | 6 => 37
  | 7 => 38  | 8 => 39  | 9 => 40  | 10 => 41 | 11 => 42 | 12 => 43 | 13 => 15
  | 14 => 44 | 15 => 45 | 16 => 46 | 17 => 21 | 18 => 22 | _ => 20

/-- Indexed family of all 20 explicit region sets of Table 9. -/
def regionDO4 (sc : StoichCoeffs) (μ₁ μ₂ : ℝ → ℝ) (m₁ s₂m : ℝ) (k : Fin 20) :
    Set SerialOpParams :=
  match k.val with
  | 0 => regionDO4_J0 μ₁ μ₂ m₁ s₂m     | 1 => regionDO4_J32 μ₁ μ₂ m₁ s₂m
  | 2 => regionDO4_J33 μ₁ μ₂ m₁ s₂m    | 3 => regionDO4_J34 μ₁ μ₂ m₁ s₂m
  | 4 => regionDO4_J35 μ₁ μ₂ m₁ s₂m    | 5 => regionDO4_J36 sc μ₁ μ₂ m₁ s₂m
  | 6 => regionDO4_J37 sc μ₁ μ₂ m₁ s₂m | 7 => regionDO4_J38 sc μ₁ μ₂ m₁ s₂m
  | 8 => regionDO4_J39 sc μ₁ μ₂ m₁ s₂m | 9 => regionDO4_J40 sc μ₁ μ₂ m₁ s₂m
  | 10 => regionDO4_J41 sc μ₁ μ₂ m₁ s₂m | 11 => regionDO4_J42 sc μ₁ μ₂ m₁ s₂m
  | 12 => regionDO4_J43 μ₁ μ₂ m₁ s₂m   | 13 => regionDO4_J15 μ₁ μ₂ m₁ s₂m
  | 14 => regionDO4_J44 sc μ₁ μ₂ m₁ s₂m | 15 => regionDO4_J45 sc μ₁ μ₂ m₁ s₂m
  | 16 => regionDO4_J46 sc μ₁ μ₂ m₁ s₂m | 17 => regionDO4_J21 sc μ₁ μ₂ m₁ s₂m
  | 18 => regionDO4_J22 sc μ₁ μ₂ m₁ s₂m | _ => regionDO4_J20 sc μ₁ μ₂ m₁ s₂m

/-! ## 2. Shared Regime Builders for `r > 1 / 2` -/

section HelpersDO4

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
variable (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
include h₁ h₂

omit h₂ in
/-- For `1 / 2 < r`, `r₂ m₁ < r₁ m₁`. -/
theorem r2_mul_lt_r1_mul (hr : 1 / 2 < op.r) : op.r₂ * m₁ < op.r₁ * m₁ :=
  mul_lt_mul_of_pos_right (by rw [op.r₁_def, op.r₂_def]; linarith) h₁.m₁_pos

omit h₂ in
private lemma min_lambda1_eq_one (hr : 1 / 2 < op.r) :
    min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) = lambda1One op μ₁ m₁ := by
  refine min_eq_left ?_
  by_cases hD : op.D < op.r₁ * m₁
  · exact (lambda1One_lt_lambda1Two h₁ hr hD).le
  · rw [(lambda1Two_eq_top_iff op h₁).mpr ((r2_mul_lt_r1_mul h₁ hr).le.trans (not_lt.mp hD))]
    exact le_top

omit h₂ in
private lemma lt_lambda1Two_of_lt_lambda1One (hr : 1 / 2 < op.r)
    (hs11 : (op.s1In : WithTop ℝ) < lambda1One op μ₁ m₁) :
    (op.s1In : WithTop ℝ) < lambda1Two op μ₁ m₁ :=
  hs11.trans_le (by rw [← min_lambda1_eq_one h₁ hr]; exact min_le_right _ _)

omit h₁ in
private lemma lt_D1Star_of_lt_D2Star (hr : 1 / 2 < op.r) (hs2 : 0 < op.s2In)
    (hD2s : op.D < D2Star op μ₂) : op.D < D1Star op μ₂ :=
  hD2s.trans ((D2Star_lt_D1Star_iff h₂ hs2).mpr hr)

omit h₁ in
private lemma lambda22Two_lt_of_s2m_lt_of_D2Star_lt (hs2 : s₂m < op.s2In)
    (hDs : D2Star op μ₂ < op.D) (hDm : op.D ≤ D2Max op μ₂ s₂m) :
    lambda22Two op μ₂ s₂m < (op.s2In : WithTop ℝ) := by
  have hap : μ₂ op.s2In < op.D₂ := by
    rw [op.D₂_def, lt_div_iff₀ op.r₂_pos, mul_comm, ← D2Star_def]; exact hDs
  rcases (apply_lt_iff_not_mem_lambda2 h₂ op.s2In_nonneg op.D₂_pos).mp hap with hlt | hgt
  · exact False.elim (hlt.not_ge (lambda21Two_lt_of_s2m_lt h₂ hs2 hDm).le)
  · exact hgt

omit h₁ in
private lemma tail_two_absent_of_D2Max_lt (hD2m : D2Max op μ₂ s₂m < op.D) :
    lambda21Two op μ₂ s₂m = ⊤ ∧ lambda22Two op μ₂ s₂m = ⊤ :=
  ⟨(lambda21Two_eq_top_iff op h₂).mpr (by rw [← D2Max_def]; exact hD2m),
   (lambda22Two_eq_top_iff op h₂).mpr (by rw [← D2Max_def]; exact hD2m)⟩

private lemma tail_absent_of_D1Max_lt (hD1m : D1Max op μ₂ s₂m < op.D) :
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
      E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
      E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m := by
  have h21 : lambda21One op μ₂ s₂m = ⊤ :=
    (lambda21One_eq_top_iff op h₂).mpr (by rw [← D1Max_def]; exact hD1m)
  have h22 : lambda22One op μ₂ s₂m = ⊤ :=
    (lambda22One_eq_top_iff op h₂).mpr (by rw [← D1Max_def]; exact hD1m)
  exact ⟨e01_01_absent_of h₁ h₂ (h21 ▸ le_top), e02_01_absent_of h₁ h₂ (h22 ▸ le_top),
    e01_11_absent_of h₁ h₂ (Or.inr (h21 ▸ le_top)),
    e02_11_absent_of h₁ h₂ (Or.inr (h22 ▸ le_top)),
    e11_11_absent_of h₁ h₂ (le_max_of_le_right
      (by rw [F11_def, h21, Fcurve_top_right]; exact le_top)),
    e12_11_absent_of h₁ h₂ (le_max_of_le_right
      (by rw [F12_def, h22, Fcurve_top_right]; exact le_top))⟩

private lemma block_DO4_above_D2Max_unstable (hr : 1 / 2 < op.r) (hD2m : D2Max op μ₂ s₂m < op.D)
    (hs11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧
      E00_02_Absent sc op μ₁ μ₂ s₂m ∧ E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
      E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
      (phi1 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ) ∨ (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m) := by
  obtain ⟨h21t, h22t⟩ := tail_two_absent_of_D2Max_lt h₂ hD2m
  have hp1 : phi1 sc op μ₁ μ₂ m₁ s₂m < (0 : WithBot ℝ) := by
    rw [phi1_def, h21t, phiAux_top]; exact WithBot.bot_lt_coe 0
  have hp2 : phi2 sc op μ₁ μ₂ m₁ s₂m ≤ (0 : WithBot ℝ) := by
    rw [phi2_def, h22t, phiAux_top]; exact bot_le
  exact ⟨e00_00_unstable_of h₁ h₂ (Or.inl (by rw [min_lambda1_eq_one h₁ hr]; exact hs11)),
    e00_01_absent_of h₁ h₂ (h21t ▸ le_top), e00_02_absent_of h₁ h₂ (h22t ▸ le_top),
    e10_11_absent_of h₁ h₂ (Or.inr hp1.le), e10_12_absent_of h₁ h₂ (Or.inr hp2), Or.inl hp1⟩

private lemma block_DO4_E00_above_lt_l12 (hD2m : D2Max op μ₂ s₂m < op.D)
    (hs12 : (op.s1In : WithTop ℝ) < lambda1Two op μ₁ m₁) :
    E00_10_Absent sc op μ₁ μ₂ m₁ ∧ E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
      E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
      E02_11_Absent sc op μ₁ μ₂ m₁ s₂m := by
  obtain ⟨_, h22t⟩ := tail_two_absent_of_D2Max_lt h₂ hD2m
  exact ⟨e00_10_absent_of h₁ h₂ hs12.le,
    e00_11_absent_of h₁ h₂ (le_max_of_le_left hs12.le),
    e00_12_absent_of h₁ h₂
      (le_max_of_le_right (by rw [F22_def, h22t, Fcurve_top_right]; exact le_top)),
    e01_11_absent_of h₁ h₂ (Or.inl hs12.le), e02_11_absent_of h₁ h₂ (Or.inl hs12.le)⟩

private lemma block_DO4_E00_lt_D2Star (hr : 1 / 2 < op.r) (hs2 : s₂m < op.s2In)
    (hD2s : op.D < D2Star op μ₂) (hDm1 : op.D < op.r₁ * m₁)
    (hs11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    op.D < D1Star op μ₂ ∧ op.D < D1Max op μ₂ s₂m ∧ op.D < D2Max op μ₂ s₂m ∧
      F11 sc op μ₁ μ₂ m₁ s₂m < lambda1One op μ₁ m₁ ∧
      (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m ∧
      E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧
      E00_02_Absent sc op μ₁ μ₂ s₂m ∧ E01_01_Unstable sc op μ₁ μ₂ s₂m ∧
      E02_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
      E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m := by
  have hs2_pos : 0 < op.s2In := h₂.s₂m_pos.trans hs2
  have hD1s := lt_D1Star_of_lt_D2Star h₂ hr hs2_pos hD2s
  have hD1m := hD1s.trans_le (D1Star_le_D1Max h₂)
  have hD2m := hD2s.trans_le (D2Star_le_D2Max h₂)
  have hb1 := btwn_lambda2One_of_lt_D1Star h₂ hD1s
  have hb2 := btwn_lambda2Two_of_lt_D2Star h₂ hD2s
  have hF11 := (propPositionCurv_one_lt (sc := sc) h₁ h₂ hDm1 (by rw [← D1Star_def]; exact hD1s)).1
  have hp1 := lem2D_phi1_pos (sc := sc) h₁ hs11 hb2.1
  exact ⟨hD1s, hD1m, hD2m, hF11, hp1,
    e00_00_unstable_of h₁ h₂ (Or.inl (by rw [min_lambda1_eq_one h₁ hr]; exact hs11)),
    e00_01_unstable_of h₁ h₂ hb2.1 (Or.inl (by rw [min_lambda1_eq_one h₁ hr]; exact hs11)),
    e00_02_absent_of h₁ h₂ hb2.2.le,
    e01_01_unstable_of h₁ h₂ hb1.1 (by rw [min_lambda1_eq_one h₁ hr]; exact hs11),
    e02_01_absent_of h₁ h₂ hb1.2.le, e02_11_absent_of h₁ h₂ (Or.inr hb1.2.le),
    e11_11_stabilizable_of h₁ h₂ (max_lt hs11 (hF11.trans hs11)) (by rw [← D1Max_def]; exact hD1m)⟩

private lemma block_DO4_btwn_D2Star_D2Max (hr : 1 / 2 < op.r) (hs2 : s₂m < op.s2In)
    (hD2s : D2Star op μ₂ < op.D) (hDm1 : op.D < op.r₁ * m₁)
    (hD1s : op.D < D1Star op μ₂) (hD2m : op.D < D2Max op μ₂ s₂m)
    (hs11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ)) :
    op.D < D1Max op μ₂ s₂m ∧ F11 sc op μ₁ μ₂ m₁ s₂m < lambda1One op μ₁ m₁ ∧
      (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m ∧ (0 : WithBot ℝ) < phi2 sc op μ₁ μ₂ m₁ s₂m ∧
      E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧
      E00_02_Unstable sc op μ₁ μ₂ s₂m ∧ E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
      E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
      E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m := by
  have hD1m := hD1s.trans_le (D1Star_le_D1Max h₂)
  have hb1 := btwn_lambda2One_of_lt_D1Star h₂ hD1s
  have hl21_2 := lambda21Two_lt_of_s2m_lt h₂ hs2 hD2m.le
  have hl22_2 := lambda22Two_lt_of_s2m_lt_of_D2Star_lt h₂ hs2 hD2s hD2m.le
  have hF11 := (propPositionCurv_one_lt (sc := sc) h₁ h₂ hDm1 (by rw [← D1Star_def]; exact hD1s)).1
  have hp1 := lem2D_phi1_pos (sc := sc) h₁ hs11 hl21_2
  have hp2 := lem2D_phi2_pos (sc := sc) h₁ hs11 hl22_2
  exact ⟨hD1m, hF11, hp1, hp2,
    e00_00_unstable_of h₁ h₂ (Or.inl (by rw [min_lambda1_eq_one h₁ hr]; exact hs11)),
    e00_01_unstable_of h₁ h₂ hl21_2 (Or.inl (by rw [min_lambda1_eq_one h₁ hr]; exact hs11)),
    e00_02_unstable_of h₁ h₂ hl22_2, e10_12_unstable_of h₁ h₂ hs11 hp2,
    e01_01_unstable_of h₁ h₂ hb1.1 (by rw [min_lambda1_eq_one h₁ hr]; exact hs11),
    e02_01_absent_of h₁ h₂ hb1.2.le, e02_11_absent_of h₁ h₂ (Or.inr hb1.2.le),
    e11_11_stabilizable_of h₁ h₂ (max_lt hs11 (hF11.trans hs11)) (by rw [← D1Max_def]; exact hD1m)⟩

end HelpersDO4

/-! ## 3. Proposition 5.2 (`\label{propstabstabDO1}` Item 4) for All 20 Regions of `DO4` -/

section RegionTheoremsDO4

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
variable (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
include h₁ h₂

/-- Region `\mathcal{J}_0` (`r > 1 / 2`, `S_2^m < S_2^{in}`) implies `regionBehaviorJ0`. -/
theorem regionBehaviorJ0_of_mem_DO4 (hop : op ∈ regionDO4_J0 μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ0 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, _, hD1m, hs11⟩
  have hD2m := ((D2Max_lt_D1Max_iff h₂).mpr hr).trans hD1m
  have h21_1 : (op.s2In : WithTop ℝ) < lambda21One op μ₂ s₂m := by
    rw [(lambda21One_eq_top_iff op h₂).mpr (by rw [← D1Max_def]; exact hD1m)]
    exact WithTop.coe_lt_top _
  have h21_2 : (op.s2In : WithTop ℝ) < lambda21Two op μ₂ s₂m := by
    rw [(lambda21Two_eq_top_iff op h₂).mpr (by rw [← D2Max_def]; exact hD2m)]
    exact WithTop.coe_lt_top _
  have hs12 := lt_lambda1Two_of_lt_lambda1One h₁ hr hs11
  have hmin : (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) := by
    rw [min_lambda1_eq_one h₁ hr]; exact hs11
  have ht := tail_absent_all (sc := sc) h₁ h₂ hs11.le h21_1.le
  exact ⟨e00_00_les_of h₁ h₂ hmin (Or.inl h21_1) (Or.inl h21_2),
    e00_01_absent_of h₁ h₂ h21_2.le,
    e00_02_absent_of h₁ h₂ (h21_2.le.trans (lambda21_le_lambda22 h₂ op.D₂)),
    e00_10_absent_of h₁ h₂ hs12.le, e00_11_absent_of h₁ h₂ (le_max_of_le_left hs12.le),
    e00_12_absent_of h₁ h₂ (le_max_of_le_left hs12.le),
    ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2.1, ht.2.2.2.2.2.2.1,
    ht.2.2.2.2.2.2.2.1, ht.2.2.2.2.2.2.2.2⟩

/-- Region `\mathcal{J}_{32}` (`r > 1 / 2`, `S_2^m < S_2^{in}`) implies `regionBehaviorJ32`. -/
theorem regionBehaviorJ32_of_mem_DO4 (hop : op ∈ regionDO4_J32 μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ32 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, _, ⟨hD1m, _⟩, hs11, hs12⟩
  have hD2m := ((D2Max_lt_D1Max_iff h₂).mpr hr).trans hD1m
  have hb := block_DO4_above_D2Max_unstable (sc := sc) h₁ h₂ hr hD2m hs11
  have he := block_DO4_E00_above_lt_l12 (sc := sc) h₁ h₂ hD2m hs12
  have ht := tail_absent_of_D1Max_lt (sc := sc) h₁ h₂ hD1m
  exact ⟨hb.1, hb.2.1, hb.2.2.1, he.1, he.2.1, he.2.2.1,
    e10_10_les_of h₁ h₂ hs11 (Or.inl (by rw [← D1Max_def]; exact hD1m)) hb.2.2.2.2.2,
    hb.2.2.2.1, hb.2.2.2.2.1, ht.1, ht.2.1, ht.2.2.1, ht.2.2.2.1, ht.2.2.2.2.1, ht.2.2.2.2.2⟩

/-- Region `\mathcal{J}_{33}` (`r > 1 / 2`, `S_2^m < S_2^{in}`) implies `regionBehaviorJ33`. -/
theorem regionBehaviorJ33_of_mem_DO4 (hop : op ∈ regionDO4_J33 μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ33 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, ⟨hDlo, hDhi⟩, hs11, hs12⟩
  have hD2m := (le_max_left _ _).trans_lt hDlo
  have hD1s := (le_max_right _ _).trans_lt hDlo
  have hDm1 := hDhi.trans_le (min_le_left _ _)
  have hD1m := hDhi.trans_le (min_le_right _ _)
  have hl21_1 := lambda21One_lt_of_s2m_lt h₂ hs2 hD1m.le
  have hl22_1 := lambda22One_lt_of_s2m_lt_of_D1Star_lt h₂ hs2 hD1s hD1m.le
  have hcurv1 := propPositionCurv_one_gt_ge (sc := sc) h₁ h₂
    (lt_min_iff.mpr ⟨hDm1, by rw [← D1Max_def]; exact hD1m⟩)
    (by rw [← D1Star_def]; exact hD1s) hs2.le
  have hF12 := hcurv1.2.trans hs11
  have hb := block_DO4_above_D2Max_unstable (sc := sc) h₁ h₂ hr hD2m hs11
  have he := block_DO4_E00_above_lt_l12 (sc := sc) h₁ h₂ hD2m hs12
  exact ⟨hb.1, hb.2.1, hb.2.2.1, he.1, he.2.1, he.2.2.1,
    e10_10_les_of h₁ h₂ hs11 (Or.inr (Or.inr hF12)) hb.2.2.2.2.2,
    hb.2.2.2.1, hb.2.2.2.2.1,
    e01_01_unstable_of h₁ h₂ hl21_1 (by rw [min_lambda1_eq_one h₁ hr]; exact hs11),
    e02_01_unstable_of h₁ h₂ hl22_1, he.2.2.2.1, he.2.2.2.2,
    e11_11_stabilizable_of h₁ h₂ (max_lt hs11 (hcurv1.1.trans hF12))
      (by rw [← D1Max_def]; exact hD1m),
    e12_11_unstable_of h₁ h₂ (max_lt hs11 hF12)⟩

/-- Region `\mathcal{J}_{34}` (`r > 1 / 2`, `S_2^m < S_2^{in}`) implies `regionBehaviorJ34`. -/
theorem regionBehaviorJ34_of_mem_DO4 (hop : op ∈ regionDO4_J34 μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ34 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, ⟨hDlo, hD1m⟩, hs11⟩
  have hD2m := (le_max_left _ _).trans_lt hDlo
  have hD1s := (le_max_right _ _).trans_lt hDlo
  have hl21_1 := lambda21One_lt_of_s2m_lt h₂ hs2 hD1m.le
  have hl22_1 := lambda22One_lt_of_s2m_lt_of_D1Star_lt h₂ hs2 hD1s hD1m.le
  have hs12 := lt_lambda1Two_of_lt_lambda1One h₁ hr hs11
  have hmin : (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) := by
    rw [min_lambda1_eq_one h₁ hr]; exact hs11
  have he := block_DO4_E00_above_lt_l12 (sc := sc) h₁ h₂ hD2m hs12
  obtain ⟨h21t, h22t⟩ := tail_two_absent_of_D2Max_lt h₂ hD2m
  exact ⟨e00_00_les_of h₁ h₂ hmin (Or.inr hl22_1) (Or.inl (h21t ▸ WithTop.coe_lt_top _)),
    e00_01_absent_of h₁ h₂ (h21t ▸ le_top), e00_02_absent_of h₁ h₂ (h22t ▸ le_top),
    he.1, he.2.1, he.2.2.1,
    e10_10_absent_of h₁ h₂ hs11.le, e10_11_absent_of h₁ h₂ (Or.inl hs11.le),
    e10_12_absent_of h₁ h₂ (Or.inl hs11.le),
    e01_01_les_of h₁ h₂ hl21_1 (by rw [← D1Max_def]; exact hD1m) hmin,
    e02_01_unstable_of h₁ h₂ hl22_1, he.2.2.2.1, he.2.2.2.2,
    e11_11_absent_of h₁ h₂ (le_max_of_le_left hs11.le),
    e12_11_absent_of h₁ h₂ (le_max_of_le_left hs11.le)⟩

/-- Region `\mathcal{J}_{35}` (`r > 1 / 2`, `S_2^m < S_2^{in}`) implies `regionBehaviorJ35`. -/
theorem regionBehaviorJ35_of_mem_DO4 (hop : op ∈ regionDO4_J35 μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ35 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, _, ⟨hD2m, hD1s⟩, hs11⟩
  have hD1m := hD1s.trans_le (D1Star_le_D1Max h₂)
  have hb1 := btwn_lambda2One_of_lt_D1Star h₂ hD1s
  have hs12 := lt_lambda1Two_of_lt_lambda1One h₁ hr hs11
  have hmin : (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) := by
    rw [min_lambda1_eq_one h₁ hr]; exact hs11
  have he := block_DO4_E00_above_lt_l12 (sc := sc) h₁ h₂ hD2m hs12
  obtain ⟨h21t, h22t⟩ := tail_two_absent_of_D2Max_lt h₂ hD2m
  exact ⟨e00_00_unstable_of h₁ h₂ (Or.inr (Or.inl hb1)),
    e00_01_absent_of h₁ h₂ (h21t ▸ le_top), e00_02_absent_of h₁ h₂ (h22t ▸ le_top),
    he.1, he.2.1, he.2.2.1,
    e10_10_absent_of h₁ h₂ hs11.le, e10_11_absent_of h₁ h₂ (Or.inl hs11.le),
    e10_12_absent_of h₁ h₂ (Or.inl hs11.le),
    e01_01_les_of h₁ h₂ hb1.1 (by rw [← D1Max_def]; exact hD1m) hmin,
    e02_01_absent_of h₁ h₂ hb1.2.le, he.2.2.2.1, he.2.2.2.2,
    e11_11_absent_of h₁ h₂ (le_max_of_le_left hs11.le),
    e12_11_absent_of h₁ h₂ (le_max_of_le_left hs11.le)⟩

/-- Region `\mathcal{J}_{36}` (`r > 1 / 2`, `S_2^m < S_2^{in}`) implies `regionBehaviorJ36`. -/
theorem regionBehaviorJ36_of_mem_DO4 (hop : op ∈ regionDO4_J36 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ36 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, _, ⟨hD2m, hDhi⟩, hs11, hs1hi⟩
  have hDm1 := hDhi.trans_le (min_le_left _ _)
  have hD1s := hDhi.trans_le (min_le_right _ _)
  have hD1m := hD1s.trans_le (D1Star_le_D1Max h₂)
  have hs12 := hs1hi.trans_le (min_le_left _ _)
  have hF12 := hs1hi.trans_le (min_le_right _ _)
  have hb1 := btwn_lambda2One_of_lt_D1Star h₂ hD1s
  have hF11 := (propPositionCurv_one_lt (sc := sc) h₁ h₂ hDm1 (by rw [← D1Star_def]; exact hD1s)).1
  have hb := block_DO4_above_D2Max_unstable (sc := sc) h₁ h₂ hr hD2m hs11
  have he := block_DO4_E00_above_lt_l12 (sc := sc) h₁ h₂ hD2m hs12
  exact ⟨hb.1, hb.2.1, hb.2.2.1, he.1, he.2.1, he.2.2.1,
    e10_10_unstable_of h₁ h₂ hs11 (Or.inl ⟨hF11.trans hs11, hF12⟩),
    hb.2.2.2.1, hb.2.2.2.2.1,
    e01_01_unstable_of h₁ h₂ hb1.1 (by rw [min_lambda1_eq_one h₁ hr]; exact hs11),
    e02_01_absent_of h₁ h₂ hb1.2.le, he.2.2.2.1, he.2.2.2.2,
    e11_11_stabilizable_of h₁ h₂ (max_lt hs11 (hF11.trans hs11)) (by rw [← D1Max_def]; exact hD1m),
    e12_11_absent_of h₁ h₂ (le_max_of_le_right hF12.le)⟩

/-- Region `\mathcal{J}_{37}` (`r > 1 / 2`, `S_2^m < S_2^{in}`) implies `regionBehaviorJ37`. -/
theorem regionBehaviorJ37_of_mem_DO4 (hop : op ∈ regionDO4_J37 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ37 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, _, ⟨hD2m, hDhi⟩, hs12, hF12⟩
  have hDm2 := hDhi.trans_le (min_le_left _ _)
  have hDm1 := hDm2.trans (r2_mul_lt_r1_mul h₁ hr)
  have hD1s := hDhi.trans_le (min_le_right _ _)
  have hD1m := hD1s.trans_le (D1Star_le_D1Max h₂)
  have hs11 := (lambda1One_lt_lambda1Two h₁ hr hDm1).trans hs12
  have hb1 := btwn_lambda2One_of_lt_D1Star h₂ hD1s
  have hF11 := (propPositionCurv_one_lt (sc := sc) h₁ h₂ hDm1 (by rw [← D1Star_def]; exact hD1s)).1
  have hb := block_DO4_above_D2Max_unstable (sc := sc) h₁ h₂ hr hD2m hs11
  obtain ⟨_, h22t⟩ := tail_two_absent_of_D2Max_lt h₂ hD2m
  exact ⟨hb.1, hb.2.1, hb.2.2.1, e00_10_unstable_of h₁ h₂ hs12 (Or.inr (Or.inl hb1)),
    e00_11_absent_of h₁ h₂ (le_max_of_le_right
      (by rw [F21_def, (tail_two_absent_of_D2Max_lt h₂ hD2m).1, Fcurve_top_right]; exact le_top)),
    e00_12_absent_of h₁ h₂
      (le_max_of_le_right (by rw [F22_def, h22t, Fcurve_top_right]; exact le_top)),
    e10_10_unstable_of h₁ h₂ hs11 (Or.inl ⟨hF11.trans hs11, hF12⟩),
    hb.2.2.2.1, hb.2.2.2.2.1,
    e01_01_unstable_of h₁ h₂ hb1.1 (by rw [min_lambda1_eq_one h₁ hr]; exact hs11),
    e02_01_absent_of h₁ h₂ hb1.2.le, e01_11_unstable_of h₁ h₂ hs12 hb1.1 hs11,
    e02_11_absent_of h₁ h₂ (Or.inr hb1.2.le),
    e11_11_stabilizable_of h₁ h₂ (max_lt hs11 (hF11.trans hs11)) (by rw [← D1Max_def]; exact hD1m),
    e12_11_absent_of h₁ h₂ (le_max_of_le_right hF12.le)⟩

/-- Region `\mathcal{J}_{38}` (`r > 1 / 2`, `S_2^m < S_2^{in}`) implies `regionBehaviorJ38`. -/
theorem regionBehaviorJ38_of_mem_DO4 (hop : op ∈ regionDO4_J38 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ38 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, _, ⟨hD2m, hDhi⟩, hF12, hs12⟩
  have hDm1 := hDhi.trans_le (min_le_left _ _)
  have hD1s := hDhi.trans_le (min_le_right _ _)
  have hD1m := hD1s.trans_le (D1Star_le_D1Max h₂)
  have hcurv1 := propPositionCurv_one_lt (sc := sc) h₁ h₂ hDm1 (by rw [← D1Star_def]; exact hD1s)
  have hs11 := hcurv1.2.trans hF12
  have hb1 := btwn_lambda2One_of_lt_D1Star h₂ hD1s
  have hb := block_DO4_above_D2Max_unstable (sc := sc) h₁ h₂ hr hD2m hs11
  have he := block_DO4_E00_above_lt_l12 (sc := sc) h₁ h₂ hD2m hs12
  exact ⟨hb.1, hb.2.1, hb.2.2.1, he.1, he.2.1, he.2.2.1,
    e10_10_les_of h₁ h₂ hs11 (Or.inr (Or.inr hF12)) hb.2.2.2.2.2,
    hb.2.2.2.1, hb.2.2.2.2.1,
    e01_01_unstable_of h₁ h₂ hb1.1 (by rw [min_lambda1_eq_one h₁ hr]; exact hs11),
    e02_01_absent_of h₁ h₂ hb1.2.le, he.2.2.2.1, he.2.2.2.2,
    e11_11_stabilizable_of h₁ h₂ (max_lt hs11 (hcurv1.1.trans hs11))
      (by rw [← D1Max_def]; exact hD1m),
    e12_11_unstable_of h₁ h₂ (max_lt hs11 hF12)⟩

/-- Region `\mathcal{J}_{39}` (`r > 1 / 2`, `S_2^m < S_2^{in}`) implies `regionBehaviorJ39`. -/
theorem regionBehaviorJ39_of_mem_DO4 (hop : op ∈ regionDO4_J39 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ39 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, _, ⟨hD2m, hDhi⟩, hmax⟩
  have hDm2 := hDhi.trans_le (min_le_left _ _)
  have hDm1 := hDm2.trans (r2_mul_lt_r1_mul h₁ hr)
  have hD1s := hDhi.trans_le (min_le_right _ _)
  have hD1m := hD1s.trans_le (D1Star_le_D1Max h₂)
  have hs12 := (le_max_left _ _).trans_lt hmax
  have hF12 := (le_max_right _ _).trans_lt hmax
  have hs11 := (lambda1One_lt_lambda1Two h₁ hr hDm1).trans hs12
  have hb1 := btwn_lambda2One_of_lt_D1Star h₂ hD1s
  have hF11 := (propPositionCurv_one_lt (sc := sc) h₁ h₂ hDm1 (by rw [← D1Star_def]; exact hD1s)).1
  have hb := block_DO4_above_D2Max_unstable (sc := sc) h₁ h₂ hr hD2m hs11
  obtain ⟨h21t, h22t⟩ := tail_two_absent_of_D2Max_lt h₂ hD2m
  exact ⟨hb.1, hb.2.1, hb.2.2.1, e00_10_unstable_of h₁ h₂ hs12 (Or.inr (Or.inl hb1)),
    e00_11_absent_of h₁ h₂
      (le_max_of_le_right (by rw [F21_def, h21t, Fcurve_top_right]; exact le_top)),
    e00_12_absent_of h₁ h₂
      (le_max_of_le_right (by rw [F22_def, h22t, Fcurve_top_right]; exact le_top)),
    e10_10_les_of h₁ h₂ hs11 (Or.inr (Or.inr hF12)) hb.2.2.2.2.2,
    hb.2.2.2.1, hb.2.2.2.2.1,
    e01_01_unstable_of h₁ h₂ hb1.1 (by rw [min_lambda1_eq_one h₁ hr]; exact hs11),
    e02_01_absent_of h₁ h₂ hb1.2.le, e01_11_unstable_of h₁ h₂ hs12 hb1.1 hs11,
    e02_11_absent_of h₁ h₂ (Or.inr hb1.2.le),
    e11_11_stabilizable_of h₁ h₂ (max_lt hs11 (hF11.trans hs11)) (by rw [← D1Max_def]; exact hD1m),
    e12_11_unstable_of h₁ h₂ (max_lt hs11 hF12)⟩

/-- Region `\mathcal{J}_{40}` (`r > 1 / 2`, `S_2^m < S_2^{in}`) implies `regionBehaviorJ40`. -/
theorem regionBehaviorJ40_of_mem_DO4 (hop : op ∈ regionDO4_J40 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ40 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, ⟨hD2s, hDhi⟩, hmax⟩
  have hDm2 := hDhi.trans_le (min_le_left _ _)
  have hDm1 := hDm2.trans (r2_mul_lt_r1_mul h₁ hr)
  have hD1s := hDhi.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hD2m := hDhi.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hs12 := (le_max_left _ _).trans_lt hmax
  have hF12 := (le_max_right _ _).trans_lt hmax
  have hs11 := (lambda1One_lt_lambda1Two h₁ hr hDm1).trans hs12
  have hb1 := btwn_lambda2One_of_lt_D1Star h₂ hD1s
  have hcurv2 := propPositionCurv_two_gt_ge (sc := sc) h₁ h₂
    (lt_min_iff.mpr ⟨hDm2, by rw [← D2Max_def]; exact hD2m⟩)
    (by rw [← D2Star_def]; exact hD2s) hs2.le
  have hF22 := hcurv2.2.trans hs12
  have hF21 := hcurv2.1.trans hF22
  have hb := block_DO4_btwn_D2Star_D2Max (sc := sc) h₁ h₂ hr hs2 hD2s hDm1 hD1s hD2m hs11
  exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
    e00_10_unstable_of h₁ h₂ hs12 (Or.inr (Or.inl hb1)),
    e00_11_unstable_of h₁ h₂ (max_lt hs12 hF21) (Or.inr hb1),
    e00_12_unstable_of h₁ h₂ (max_lt hs12 hF22),
    e10_10_les_of h₁ h₂ hs11 (Or.inr (Or.inr hF12)) (Or.inr hb.2.2.2.1),
    e10_11_les_of h₁ h₂ hs11 hb.2.2.1 (by rw [← D2Max_def]; exact hD2m) (Or.inr (Or.inr hF12)),
    hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1,
    e01_11_unstable_of h₁ h₂ hs12 hb1.1 hs11,
    hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2,
    e12_11_unstable_of h₁ h₂ (max_lt hs11 hF12)⟩

/-- Region `\mathcal{J}_{41}` (`r > 1 / 2`, `S_2^m < S_2^{in}`) implies `regionBehaviorJ41`. -/
theorem regionBehaviorJ41_of_mem_DO4 (hop : op ∈ regionDO4_J41 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ41 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, ⟨hD2s, hDhi⟩, hs12, hF12⟩
  have hDm2 := hDhi.trans_le (min_le_left _ _)
  have hDm1 := hDm2.trans (r2_mul_lt_r1_mul h₁ hr)
  have hD1s := hDhi.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hD2m := hDhi.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hs11 := (lambda1One_lt_lambda1Two h₁ hr hDm1).trans hs12
  have hb1 := btwn_lambda2One_of_lt_D1Star h₂ hD1s
  have hcurv2 := propPositionCurv_two_gt_ge (sc := sc) h₁ h₂
    (lt_min_iff.mpr ⟨hDm2, by rw [← D2Max_def]; exact hD2m⟩)
    (by rw [← D2Star_def]; exact hD2s) hs2.le
  have hF22 := hcurv2.2.trans hs12
  have hF21 := hcurv2.1.trans hF22
  have hb := block_DO4_btwn_D2Star_D2Max (sc := sc) h₁ h₂ hr hs2 hD2s hDm1 hD1s hD2m hs11
  exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
    e00_10_unstable_of h₁ h₂ hs12 (Or.inr (Or.inl hb1)),
    e00_11_unstable_of h₁ h₂ (max_lt hs12 hF21) (Or.inr hb1),
    e00_12_unstable_of h₁ h₂ (max_lt hs12 hF22),
    e10_10_unstable_of h₁ h₂ hs11 (Or.inl ⟨hb.2.1.trans hs11, hF12⟩),
    e10_11_unstable_of h₁ h₂ hs11 hb.2.2.1 ⟨hb.2.1.trans hs11, hF12⟩,
    hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1,
    e01_11_unstable_of h₁ h₂ hs12 hb1.1 hs11,
    hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2,
    e12_11_absent_of h₁ h₂ (le_max_of_le_right hF12.le)⟩

/-- Region `\mathcal{J}_{42}` (`r > 1 / 2`, `S_2^m < S_2^{in}`) implies `regionBehaviorJ42`. -/
theorem regionBehaviorJ42_of_mem_DO4 (hop : op ∈ regionDO4_J42 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ42 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, ⟨hD2s, hDhi⟩, hs11, hs1hi⟩
  have hDm1 := hDhi.trans_le (min_le_left _ _)
  have hD1s := hDhi.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hD2m := hDhi.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hs12 := hs1hi.trans_le (min_le_left _ _)
  have hF12 := hs1hi.trans_le (min_le_right _ _)
  have hb := block_DO4_btwn_D2Star_D2Max (sc := sc) h₁ h₂ hr hs2 hD2s hDm1 hD1s hD2m hs11
  exact ⟨hb.2.2.2.2.1, hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1,
    e00_10_absent_of h₁ h₂ hs12.le, e00_11_absent_of h₁ h₂ (le_max_of_le_left hs12.le),
    e00_12_absent_of h₁ h₂ (le_max_of_le_left hs12.le),
    e10_10_unstable_of h₁ h₂ hs11 (Or.inl ⟨hb.2.1.trans hs11, hF12⟩),
    e10_11_unstable_of h₁ h₂ hs11 hb.2.2.1 ⟨hb.2.1.trans hs11, hF12⟩,
    hb.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1,
    e01_11_absent_of h₁ h₂ (Or.inl hs12.le),
    hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2,
    e12_11_absent_of h₁ h₂ (le_max_of_le_right hF12.le)⟩

/-- Region `\mathcal{J}_{43}` (`r > 1 / 2`, `S_2^m < S_2^{in}`) implies `regionBehaviorJ43`. -/
theorem regionBehaviorJ43_of_mem_DO4 (hop : op ∈ regionDO4_J43 μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ43 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, ⟨hD2s, hDhi⟩, hs11⟩
  have hD1s := hDhi.trans_le (min_le_left _ _)
  have hD2m := hDhi.trans_le (min_le_right _ _)
  have hD1m := hD1s.trans_le (D1Star_le_D1Max h₂)
  have hb1 := btwn_lambda2One_of_lt_D1Star h₂ hD1s
  have hl21_2 := lambda21Two_lt_of_s2m_lt h₂ hs2 hD2m.le
  have hl22_2 := lambda22Two_lt_of_s2m_lt_of_D2Star_lt h₂ hs2 hD2s hD2m.le
  have hs12 := lt_lambda1Two_of_lt_lambda1One h₁ hr hs11
  have hmin : (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) := by
    rw [min_lambda1_eq_one h₁ hr]; exact hs11
  exact ⟨e00_00_unstable_of h₁ h₂ (Or.inr (Or.inl hb1)),
    e00_01_unstable_of h₁ h₂ hl21_2 (Or.inr hb1),
    e00_02_unstable_of h₁ h₂ hl22_2,
    e00_10_absent_of h₁ h₂ hs12.le, e00_11_absent_of h₁ h₂ (le_max_of_le_left hs12.le),
    e00_12_absent_of h₁ h₂ (le_max_of_le_left hs12.le),
    e10_10_absent_of h₁ h₂ hs11.le, e10_11_absent_of h₁ h₂ (Or.inl hs11.le),
    e10_12_absent_of h₁ h₂ (Or.inl hs11.le),
    e01_01_les_of h₁ h₂ hb1.1 (by rw [← D1Max_def]; exact hD1m) hmin,
    e02_01_absent_of h₁ h₂ hb1.2.le,
    e01_11_absent_of h₁ h₂ (Or.inl hs12.le), e02_11_absent_of h₁ h₂ (Or.inl hs12.le),
    e11_11_absent_of h₁ h₂ (le_max_of_le_left hs11.le),
    e12_11_absent_of h₁ h₂ (le_max_of_le_left hs11.le)⟩

/-- Region `\mathcal{J}_{15}` (`r > 1 / 2`, `S_2^m < S_2^{in}`) implies `regionBehaviorJ15`. -/
theorem regionBehaviorJ15_of_mem_DO4 (hop : op ∈ regionDO4_J15 μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ15 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, hD2s, hs11⟩
  have hD1s := lt_D1Star_of_lt_D2Star h₂ hr (h₂.s₂m_pos.trans hs2) hD2s
  have hD1m := hD1s.trans_le (D1Star_le_D1Max h₂)
  have hb1 := btwn_lambda2One_of_lt_D1Star h₂ hD1s
  have hb2 := btwn_lambda2Two_of_lt_D2Star h₂ hD2s
  have hs12 := lt_lambda1Two_of_lt_lambda1One h₁ hr hs11
  have hmin : (op.s1In : WithTop ℝ) < min (lambda1One op μ₁ m₁) (lambda1Two op μ₁ m₁) := by
    rw [min_lambda1_eq_one h₁ hr]; exact hs11
  exact ⟨e00_00_unstable_of h₁ h₂ (Or.inr (Or.inl hb1)),
    e00_01_unstable_of h₁ h₂ hb2.1 (Or.inr hb1),
    e00_02_absent_of h₁ h₂ hb2.2.le,
    e00_10_absent_of h₁ h₂ hs12.le, e00_11_absent_of h₁ h₂ (le_max_of_le_left hs12.le),
    e00_12_absent_of h₁ h₂ (le_max_of_le_left hs12.le),
    e10_10_absent_of h₁ h₂ hs11.le, e10_11_absent_of h₁ h₂ (Or.inl hs11.le),
    e10_12_absent_of h₁ h₂ (Or.inl hs11.le),
    e01_01_les_of h₁ h₂ hb1.1 (by rw [← D1Max_def]; exact hD1m) hmin,
    e02_01_absent_of h₁ h₂ hb1.2.le,
    e01_11_absent_of h₁ h₂ (Or.inl hs12.le), e02_11_absent_of h₁ h₂ (Or.inl hs12.le),
    e11_11_absent_of h₁ h₂ (le_max_of_le_left hs11.le),
    e12_11_absent_of h₁ h₂ (le_max_of_le_left hs11.le)⟩

/-- Region `\mathcal{J}_{44}` (`r > 1 / 2`, `S_2^m < S_2^{in}`) implies `regionBehaviorJ44`. -/
theorem regionBehaviorJ44_of_mem_DO4 (hop : op ∈ regionDO4_J44 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ44 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, hDhi, hs11, hs1hi, hp2⟩
  have hDm1 := hDhi.trans_le (min_le_left _ _)
  have hD2s := hDhi.trans_le (min_le_right _ _)
  have hs12 := hs1hi.trans_le (min_le_left _ _)
  have hF12 := hs1hi.trans_le (min_le_right _ _)
  have hb := block_DO4_E00_lt_D2Star (sc := sc) h₁ h₂ hr hs2 hD2s hDm1 hs11
  exact ⟨hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
    e00_10_absent_of h₁ h₂ hs12.le, e00_11_absent_of h₁ h₂ (le_max_of_le_left hs12.le),
    e00_12_absent_of h₁ h₂ (le_max_of_le_left hs12.le),
    e10_10_unstable_of h₁ h₂ hs11 (Or.inr ⟨hb.2.2.2.2.1, hp2⟩),
    e10_11_unstable_of h₁ h₂ hs11 hb.2.2.2.2.1 ⟨hb.2.2.2.1.trans hs11, hF12⟩,
    e10_12_absent_of h₁ h₂ (Or.inr hp2.le),
    hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1,
    e01_11_absent_of h₁ h₂ (Or.inl hs12.le),
    hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2,
    e12_11_absent_of h₁ h₂ (le_max_of_le_right hF12.le)⟩

/-- Region `\mathcal{J}_{45}` (`r > 1 / 2`, `S_2^m < S_2^{in}`) implies `regionBehaviorJ45`. -/
theorem regionBehaviorJ45_of_mem_DO4 (hop : op ∈ regionDO4_J45 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ45 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, hDhi, hs11, hs1hi, hp2⟩
  have hDm1 := hDhi.trans_le (min_le_left _ _)
  have hD2s := hDhi.trans_le (min_le_right _ _)
  have hs12 := hs1hi.trans_le (min_le_left _ _)
  have hF12 := hs1hi.trans_le (min_le_right _ _)
  have hb := block_DO4_E00_lt_D2Star (sc := sc) h₁ h₂ hr hs2 hD2s hDm1 hs11
  exact ⟨hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
    e00_10_absent_of h₁ h₂ hs12.le, e00_11_absent_of h₁ h₂ (le_max_of_le_left hs12.le),
    e00_12_absent_of h₁ h₂ (le_max_of_le_left hs12.le),
    e10_10_unstable_of h₁ h₂ hs11 (Or.inl ⟨hb.2.2.2.1.trans hs11, hF12⟩),
    e10_11_unstable_of h₁ h₂ hs11 hb.2.2.2.2.1 ⟨hb.2.2.2.1.trans hs11, hF12⟩,
    e10_12_unstable_of h₁ h₂ hs11 hp2,
    hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1,
    e01_11_absent_of h₁ h₂ (Or.inl hs12.le),
    hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2,
    e12_11_absent_of h₁ h₂ (le_max_of_le_right hF12.le)⟩

/-- Region `\mathcal{J}_{46}` (`r > 1 / 2`, `S_2^m < S_2^{in}`) implies `regionBehaviorJ46`. -/
theorem regionBehaviorJ46_of_mem_DO4 (hop : op ∈ regionDO4_J46 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ46 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, hDhi, hs12, hs1hi, hp2⟩
  have hDm2 := hDhi.trans_le (min_le_left _ _)
  have hDm1 := hDm2.trans (r2_mul_lt_r1_mul h₁ hr)
  have hD2s := hDhi.trans_le (min_le_right _ _)
  have hs11 := (lambda1One_lt_lambda1Two h₁ hr hDm1).trans hs12
  have hF12 := hs1hi.trans_le (min_le_left _ _)
  have hF22 := hs1hi.trans_le (min_le_right _ _)
  have hb := block_DO4_E00_lt_D2Star (sc := sc) h₁ h₂ hr hs2 hD2s hDm1 hs11
  have hb1 := btwn_lambda2One_of_lt_D1Star h₂ hb.1
  have hF21 := (propPositionCurv_two_lt (sc := sc) h₁ h₂ hDm2 (by rw [← D2Star_def]; exact hD2s)).1
  exact ⟨hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
    e00_10_unstable_of h₁ h₂ hs12 (Or.inr (Or.inl hb1)),
    e00_11_unstable_of h₁ h₂ (max_lt hs12 (hF21.trans hs12)) (Or.inr hb1),
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hF22.le),
    e10_10_unstable_of h₁ h₂ hs11 (Or.inr ⟨hb.2.2.2.2.1, hp2⟩),
    e10_11_unstable_of h₁ h₂ hs11 hb.2.2.2.2.1 ⟨hb.2.2.2.1.trans hs11, hF12⟩,
    e10_12_absent_of h₁ h₂ (Or.inr hp2.le),
    hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1,
    e01_11_unstable_of h₁ h₂ hs12 hb1.1 hs11,
    hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2,
    e12_11_absent_of h₁ h₂ (le_max_of_le_right hF12.le)⟩

/-- Region `\mathcal{J}_{21}` (`r > 1 / 2`, `S_2^m < S_2^{in}`) implies `regionBehaviorJ21`. -/
theorem regionBehaviorJ21_of_mem_DO4 (hop : op ∈ regionDO4_J21 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ21 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, hDhi, hs12, hs1hi, hp2⟩
  have hDm2 := hDhi.trans_le (min_le_left _ _)
  have hDm1 := hDm2.trans (r2_mul_lt_r1_mul h₁ hr)
  have hD2s := hDhi.trans_le (min_le_right _ _)
  have hs11 := (lambda1One_lt_lambda1Two h₁ hr hDm1).trans hs12
  have hF12 := hs1hi.trans_le (min_le_left _ _)
  have hF22 := hs1hi.trans_le (min_le_right _ _)
  have hb := block_DO4_E00_lt_D2Star (sc := sc) h₁ h₂ hr hs2 hD2s hDm1 hs11
  have hb1 := btwn_lambda2One_of_lt_D1Star h₂ hb.1
  have hF21 := (propPositionCurv_two_lt (sc := sc) h₁ h₂ hDm2 (by rw [← D2Star_def]; exact hD2s)).1
  exact ⟨hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
    e00_10_unstable_of h₁ h₂ hs12 (Or.inr (Or.inl hb1)),
    e00_11_unstable_of h₁ h₂ (max_lt hs12 (hF21.trans hs12)) (Or.inr hb1),
    e00_12_absent_of h₁ h₂ (le_max_of_le_right hF22.le),
    e10_10_unstable_of h₁ h₂ hs11 (Or.inl ⟨hb.2.2.2.1.trans hs11, hF12⟩),
    e10_11_unstable_of h₁ h₂ hs11 hb.2.2.2.2.1 ⟨hb.2.2.2.1.trans hs11, hF12⟩,
    e10_12_unstable_of h₁ h₂ hs11 hp2,
    hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1,
    e01_11_unstable_of h₁ h₂ hs12 hb1.1 hs11,
    hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2,
    e12_11_absent_of h₁ h₂ (le_max_of_le_right hF12.le)⟩

/-- Region `\mathcal{J}_{22}` (`r > 1 / 2`, `S_2^m < S_2^{in}`) implies `regionBehaviorJ22`. -/
theorem regionBehaviorJ22_of_mem_DO4 (hop : op ∈ regionDO4_J22 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ22 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, hDhi, hF22, hF12⟩
  have hDm2 := hDhi.trans_le (min_le_left _ _)
  have hDm1 := hDm2.trans (r2_mul_lt_r1_mul h₁ hr)
  have hD2s := hDhi.trans_le (min_le_right _ _)
  have hcurv2 := propPositionCurv_two_lt (sc := sc) h₁ h₂ hDm2 (by rw [← D2Star_def]; exact hD2s)
  have hs12 := hcurv2.2.trans hF22
  have hs11 := (lambda1One_lt_lambda1Two h₁ hr hDm1).trans hs12
  have hb := block_DO4_E00_lt_D2Star (sc := sc) h₁ h₂ hr hs2 hD2s hDm1 hs11
  have hb1 := btwn_lambda2One_of_lt_D1Star h₂ hb.1
  have hp2 := zero_lt_phi2_of_max_F22_lambda1One_lt h₁ hs11 hF22
  exact ⟨hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
    e00_10_unstable_of h₁ h₂ hs12 (Or.inr (Or.inl hb1)),
    e00_11_unstable_of h₁ h₂ (max_lt hs12 (hcurv2.1.trans hs12)) (Or.inr hb1),
    e00_12_unstable_of h₁ h₂ (max_lt hs12 hF22),
    e10_10_unstable_of h₁ h₂ hs11 (Or.inl ⟨hb.2.2.2.1.trans hs11, hF12⟩),
    e10_11_unstable_of h₁ h₂ hs11 hb.2.2.2.2.1 ⟨hb.2.2.2.1.trans hs11, hF12⟩,
    e10_12_unstable_of h₁ h₂ hs11 hp2,
    hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1,
    e01_11_unstable_of h₁ h₂ hs12 hb1.1 hs11,
    hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2,
    e12_11_absent_of h₁ h₂ (le_max_of_le_right hF12.le)⟩

/-- Region `\mathcal{J}_{20}` (`r > 1 / 2`, `S_2^m < S_2^{in}`) implies `regionBehaviorJ20`. -/
theorem regionBehaviorJ20_of_mem_DO4 (hop : op ∈ regionDO4_J20 sc μ₁ μ₂ m₁ s₂m) :
    regionBehaviorJ20 sc op μ₁ μ₂ m₁ s₂m := by
  rcases hop with ⟨hr, hs2, hDhi, hmax⟩
  have hDm2 := hDhi.trans_le (min_le_left _ _)
  have hDm1 := hDm2.trans (r2_mul_lt_r1_mul h₁ hr)
  have hD2s := hDhi.trans_le (min_le_right _ _)
  have hF12 := (le_max_left _ _).trans_lt hmax
  have hF22 := (le_max_right _ _).trans_lt hmax
  have hcurv2 := propPositionCurv_two_lt (sc := sc) h₁ h₂ hDm2 (by rw [← D2Star_def]; exact hD2s)
  have hs12 := hcurv2.2.trans hF22
  have hs11 := (lambda1One_lt_lambda1Two h₁ hr hDm1).trans hs12
  have hb := block_DO4_E00_lt_D2Star (sc := sc) h₁ h₂ hr hs2 hD2s hDm1 hs11
  have hb1 := btwn_lambda2One_of_lt_D1Star h₂ hb.1
  have hp2 := zero_lt_phi2_of_max_F22_lambda1One_lt h₁ hs11 hF22
  exact ⟨hb.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
    e00_10_unstable_of h₁ h₂ hs12 (Or.inr (Or.inl hb1)),
    e00_11_unstable_of h₁ h₂ (max_lt hs12 (hcurv2.1.trans hs12)) (Or.inr hb1),
    e00_12_unstable_of h₁ h₂ (max_lt hs12 hF22),
    e10_10_les_of h₁ h₂ hs11 (Or.inr (Or.inr hF12)) (Or.inr hp2),
    e10_11_les_of h₁ h₂ hs11 hb.2.2.2.2.1 (by rw [← D2Max_def]; exact hb.2.2.1)
      (Or.inr (Or.inr hF12)),
    e10_12_unstable_of h₁ h₂ hs11 hp2,
    hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1,
    e01_11_unstable_of h₁ h₂ hs12 hb1.1 hs11,
    hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2,
    e12_11_unstable_of h₁ h₂ (max_lt hs11 hF12)⟩

/-- Unified **Proposition 5.2 (`\label{propstabstabDO1}` Item 4)**: every operating point in
`regionDO4 k` (`k : Fin 20`) realizes `regionBehaviorJi (regionIdxDO4 k)`. -/
theorem regionBehaviorJi_of_mem_DO4 (k : Fin 20)
    (hop : op ∈ regionDO4 sc μ₁ μ₂ m₁ s₂m k) :
    regionBehaviorJi sc op μ₁ μ₂ m₁ s₂m (regionIdxDO4 k) := by
  rcases k with ⟨kv, hkv⟩
  interval_cases kv
  · exact regionBehaviorJ0_of_mem_DO4 h₁ h₂ hop
  · exact regionBehaviorJ32_of_mem_DO4 h₁ h₂ hop
  · exact regionBehaviorJ33_of_mem_DO4 h₁ h₂ hop
  · exact regionBehaviorJ34_of_mem_DO4 h₁ h₂ hop
  · exact regionBehaviorJ35_of_mem_DO4 h₁ h₂ hop
  · exact regionBehaviorJ36_of_mem_DO4 h₁ h₂ hop
  · exact regionBehaviorJ37_of_mem_DO4 h₁ h₂ hop
  · exact regionBehaviorJ38_of_mem_DO4 h₁ h₂ hop
  · exact regionBehaviorJ39_of_mem_DO4 h₁ h₂ hop
  · exact regionBehaviorJ40_of_mem_DO4 h₁ h₂ hop
  · exact regionBehaviorJ41_of_mem_DO4 h₁ h₂ hop
  · exact regionBehaviorJ42_of_mem_DO4 h₁ h₂ hop
  · exact regionBehaviorJ43_of_mem_DO4 h₁ h₂ hop
  · exact regionBehaviorJ15_of_mem_DO4 h₁ h₂ hop
  · exact regionBehaviorJ44_of_mem_DO4 h₁ h₂ hop
  · exact regionBehaviorJ45_of_mem_DO4 h₁ h₂ hop
  · exact regionBehaviorJ46_of_mem_DO4 h₁ h₂ hop
  · exact regionBehaviorJ21_of_mem_DO4 h₁ h₂ hop
  · exact regionBehaviorJ22_of_mem_DO4 h₁ h₂ hop
  · exact regionBehaviorJ20_of_mem_DO4 h₁ h₂ hop

end RegionTheoremsDO4

/-! ## 4. Pairwise Disjointness of All 20 Regions in `DO4` -/

private def rowDO4Tag (k : Fin 20) : Array CellTag :=
  match k.val with
  | 0 => #[.les, .absent, .absent, .absent, .absent, .absent, .absent, .absent, .absent, .absent,
      .absent, .absent, .absent, .absent, .absent]
  | 1 => #[.unstable, .absent, .absent, .absent, .absent, .absent, .les, .absent, .absent, .absent,
      .absent, .absent, .absent, .absent, .absent]
  | 2 => #[.unstable, .absent, .absent, .absent, .absent, .absent, .les, .absent, .absent,
      .unstable, .unstable, .absent, .absent, .stab, .unstable]
  | 3 => #[.les, .absent, .absent, .absent, .absent, .absent, .absent, .absent, .absent, .les,
      .unstable, .absent, .absent, .absent, .absent]
  | 4 => #[.unstable, .absent, .absent, .absent, .absent, .absent, .absent, .absent, .absent, .les,
      .absent, .absent, .absent, .absent, .absent]
  | 5 => #[.unstable, .absent, .absent, .absent, .absent, .absent, .unstable, .absent, .absent,
      .unstable, .absent, .absent, .absent, .stab, .absent]
  | 6 => #[.unstable, .absent, .absent, .unstable, .absent, .absent, .unstable, .absent, .absent,
      .unstable, .absent, .unstable, .absent, .stab, .absent]
  | 7 => #[.unstable, .absent, .absent, .absent, .absent, .absent, .les, .absent, .absent,
      .unstable, .absent, .absent, .absent, .stab, .unstable]
  | 8 => #[.unstable, .absent, .absent, .unstable, .absent, .absent, .les, .absent, .absent,
      .unstable, .absent, .unstable, .absent, .stab, .unstable]
  | 9 => #[.unstable, .unstable, .unstable, .unstable, .unstable, .unstable, .les, .les, .unstable,
      .unstable, .absent, .unstable, .absent, .stab, .unstable]
  | 10 => #[.unstable, .unstable, .unstable, .unstable, .unstable, .unstable, .unstable, .unstable,
      .unstable, .unstable, .absent, .unstable, .absent, .stab, .absent]
  | 11 => #[.unstable, .unstable, .unstable, .absent, .absent, .absent, .unstable, .unstable,
      .unstable, .unstable, .absent, .absent, .absent, .stab, .absent]
  | 12 => #[.unstable, .unstable, .unstable, .absent, .absent, .absent, .absent, .absent, .absent,
      .les, .absent, .absent, .absent, .absent, .absent]
  | 13 => #[.unstable, .unstable, .absent, .absent, .absent, .absent, .absent, .absent, .absent,
      .les, .absent, .absent, .absent, .absent, .absent]
  | 14 => #[.unstable, .unstable, .absent, .absent, .absent, .absent, .unstable, .unstable, .absent,
      .unstable, .absent, .absent, .absent, .stab, .absent]
  | 15 => #[.unstable, .unstable, .absent, .absent, .absent, .absent, .unstable, .unstable,
      .unstable, .unstable, .absent, .absent, .absent, .stab, .absent]
  | 16 => #[.unstable, .unstable, .absent, .unstable, .unstable, .absent, .unstable, .unstable,
      .absent, .unstable, .absent, .unstable, .absent, .stab, .absent]
  | 17 => #[.unstable, .unstable, .absent, .unstable, .unstable, .absent, .unstable, .unstable,
      .unstable, .unstable, .absent, .unstable, .absent, .stab, .absent]
  | 18 => #[.unstable, .unstable, .absent, .unstable, .unstable, .unstable, .unstable, .unstable,
      .unstable, .unstable, .absent, .unstable, .absent, .stab, .absent]
  | _ => #[.unstable, .unstable, .absent, .unstable, .unstable, .unstable, .les, .les, .unstable,
      .unstable, .absent, .unstable, .absent, .stab, .unstable]

private lemma rowDO4Tag_size : ∀ k : Fin 20, (rowDO4Tag k).size = 15 := by decide

private lemma rowDO4Tag_sound {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} (k : Fin 20) (hb : regionBehaviorJi sc op μ₁ μ₂ m₁ s₂m (regionIdxDO4 k)) :
    tupleHolds sc op μ₁ μ₂ m₁ s₂m (rowDO4Tag k) (rowDO4Tag_size k) := by
  rcases k with ⟨kv, hkv⟩
  interval_cases kv <;> exact hb

private lemma rowDO4Tag_incompat :
    ∀ k₁ k₂ : Fin 20, k₁ ≠ k₂ →
      ∃ c : Fin 15, cellIncompatible
        ((rowDO4Tag k₁)[c.val]'(by simp [rowDO4Tag_size]))
        ((rowDO4Tag k₂)[c.val]'(by simp [rowDO4Tag_size])) = true := by
  decide

/-- **Pairwise disjointness** of all 20 explicit region sets `regionDO4 0`..`regionDO4 19` of
Table 9. -/
theorem pairwise_disjoint_DO4 {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ}
    {m₁ s₂m : ℝ} (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
    {k₁ k₂ : Fin 20} (hne : k₁ ≠ k₂)
    (h1 : op ∈ regionDO4 sc μ₁ μ₂ m₁ s₂m k₁)
    (h2 : op ∈ regionDO4 sc μ₁ μ₂ m₁ s₂m k₂) : False := by
  obtain ⟨c, hc⟩ := rowDO4Tag_incompat k₁ k₂ hne
  have ht1 := rowDO4Tag_sound k₁ (regionBehaviorJi_of_mem_DO4 h₁ h₂ k₁ h1)
  have ht2 := rowDO4Tag_sound k₂ (regionBehaviorJi_of_mem_DO4 h₁ h₂ k₂ h2)
  exact cellHolds_disjoint hc (cellHolds_of_tupleHolds ht1 c) (cellHolds_of_tupleHolds ht2 c)

/-! ## 5. Tabulated Benchmark Slice `FigDO4` (`r = 7/10`, `S₂^{in} = 150`, `m₁ = 6/10`) -/

private lemma tabHaldanePeak_bounds_do4 : 48 < tabHaldanePeak ∧ tabHaldanePeak < 49 := by
  have hp_pos : 0 < tabHaldanePeak := haldanePeak_pos (by norm_num) (by norm_num)
  have hp_sq : tabHaldanePeak ^ 2 = (928 / 100 : ℝ) * 256 :=
    haldanePeak_sq (by norm_num) (by norm_num)
  exact ⟨by nlinarith, by nlinarith⟩

/-- On the `FigDO4` slice (`r = 7 / 10`, `S_2^{in} = 150`, `m_1 = 6 / 10`), `\lambda_1^2 < F_{12}`
holds on all of `D < D_2^m`. -/
theorem figDO4_lambda1Two_lt_F12 {op : SerialOpParams} (hr : op.r = 7 / 10) (hs2 : op.s2In = 150)
    (hD : op.D < D2Max op tabHaldane tabHaldanePeak) :
    lambda1Two op tabMonod06 (6 / 10) <
      F12 tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak := by
  have hr1 : op.r₁ = 7 / 10 := by rw [op.r₁_def, hr]
  have hr2 : op.r₂ = 3 / 10 := by rw [op.r₂_def, hr]; norm_num
  have hp := tabHaldane_peak_bounds
  have hD2_lt : op.D₂ < tabMonod06 60 := by
    rw [op.D₂_def, hr2]
    rw [D2Max_def, hr2] at hD
    have hD2_ub : op.D / (3 / 10 : ℝ) < 536 / 1000 := by rw [div_lt_iff₀ (by norm_num)]; linarith
    have hm60 : (536 / 1000 : ℝ) < tabMonod06 60 := by
      rw [tabMonod06_def, monodGrowth_def]; norm_num
    exact hD2_ub.trans hm60
  have hl12_lt : lambda1Two op tabMonod06 (6 / 10) < ((60 : ℝ) : WithTop ℝ) := by
    rw [lambda1Two_def, lambda1_lt_iff_apply_gt tabMonod06_isMono (by norm_num) op.D₂_pos]
    exact hD2_lt
  have hD1_lt : op.D₁ < tabHaldane 560 := by
    rw [op.D₁_def, hr1]
    rw [D2Max_def, hr2] at hD
    have hD1_ub : op.D / (7 / 10 : ℝ) < 23 / 100 := by rw [div_lt_iff₀ (by norm_num)]; linarith
    have h560 : (23 / 100 : ℝ) < tabHaldane 560 := by
      rw [tabHaldane_def, haldaneGrowth_def]; norm_num
    exact hD1_ub.trans h560
  have hl22_gt : ((560 : ℝ) : WithTop ℝ) < lambda22One op tabHaldane tabHaldanePeak := by
    rw [lambda22One_def]
    exact ((lt_apply_iff_btwn_lambda2 tabHaldane_isInhibited (by norm_num) op.D₁_pos).mp hD1_lt).2
  have hD1m : op.D < D1Max op tabHaldane tabHaldanePeak :=
    hD.trans ((D2Max_lt_D1Max_iff tabHaldane_isInhibited).mpr (by linarith))
  have hDm1 : op.D < op.r₁ * (6 / 10) := by
    rw [D2Max_def, hr2] at hD; rw [hr1]; linarith
  obtain ⟨l₁₁, hl₁₁⟩ :=
    WithTop.ne_top_iff_exists.mp ((lambda1One_ne_top_iff op tabMonod06_isMono).mpr hDm1)
  obtain ⟨l₂₂, hl₂₂⟩ := WithTop.ne_top_iff_exists.mp
    ((lambda22One_ne_top_iff op tabHaldane_isInhibited).mpr (by rw [← D1Max_def]; exact hD1m.le))
  have hl₁₁_pos : 0 < l₁₁ := pos_of_lambda1_eq_coe hl₁₁.symm
  have h560_lt : 560 < l₂₂ := WithTop.coe_lt_coe.mp (hl₂₂ ▸ hl22_gt)
  have hF12_gt : ((60 : ℝ) : WithTop ℝ) <
      F12 tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak := by
    rw [F12_def, ← hl₁₁, ← hl₂₂, Fcurve_coe_coe, WithTop.coe_lt_coe, hs2]
    change (60 : ℝ) < l₁₁ + (4214 / 100 : ℝ) / (1165 / 10) * (l₂₂ - 150)
    linarith
  exact hl12_lt.trans hF12_gt

/-- On the `FigDO4` slice (`r = 7 / 10`, `S_2^{in} = 150`, `m_1 = 6 / 10`), `F_{22} < F_{12}` holds
on all of `D < D_2^*`. -/
theorem figDO4_F22_lt_F12 {op : SerialOpParams} (hr : op.r = 7 / 10) (hs2 : op.s2In = 150)
    (hD : op.D < D2Star op tabHaldane) :
    F22 tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak <
      F12 tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak := by
  have hr1 : op.r₁ = 7 / 10 := by rw [op.r₁_def, hr]
  have hr2 : op.r₂ = 3 / 10 := by rw [op.r₂_def, hr]; norm_num
  have hD2m : op.D < D2Max op tabHaldane tabHaldanePeak :=
    hD.trans (D2Star_lt_D2Max_of_ne tabHaldane_isInhibited
      (by linarith [tabHaldanePeak_bounds_do4.2]))
  have hD1s : op.D < D1Star op tabHaldane :=
    lt_D1Star_of_lt_D2Star tabHaldane_isInhibited (by linarith) (by linarith) hD
  have hD1m : op.D < D1Max op tabHaldane tabHaldanePeak :=
    hD1s.trans_le (D1Star_le_D1Max tabHaldane_isInhibited)
  have hp := tabHaldane_peak_bounds
  have hDm2 : op.D < op.r₂ * (6 / 10) := by
    rw [D2Max_def, hr2] at hD2m; rw [hr2]; linarith
  have hDm1 : op.D < op.r₁ * (6 / 10) :=
    hDm2.trans (r2_mul_lt_r1_mul tabMonod06_isMono (by linarith))
  have hD2_lt : op.D₂ < tabMonod06 60 := by
    rw [op.D₂_def, hr2]; rw [D2Max_def, hr2] at hD2m
    have hD2_ub : op.D / (3 / 10 : ℝ) < 536 / 1000 := by rw [div_lt_iff₀ (by norm_num)]; linarith
    exact hD2_ub.trans (by rw [tabMonod06_def, monodGrowth_def]; norm_num)
  have hl12_lt : lambda1Two op tabMonod06 (6 / 10) < ((60 : ℝ) : WithTop ℝ) := by
    rw [lambda1Two_def, lambda1_lt_iff_apply_gt tabMonod06_isMono (by norm_num) op.D₂_pos]
    exact hD2_lt
  obtain ⟨l₁₁, hl₁₁⟩ :=
    WithTop.ne_top_iff_exists.mp ((lambda1One_ne_top_iff op tabMonod06_isMono).mpr hDm1)
  obtain ⟨l₁₂, hl₁₂⟩ :=
    WithTop.ne_top_iff_exists.mp ((lambda1Two_ne_top_iff op tabMonod06_isMono).mpr hDm2)
  obtain ⟨s₁, hs₁⟩ := WithTop.ne_top_iff_exists.mp
    ((lambda22One_ne_top_iff op tabHaldane_isInhibited).mpr (by rw [← D1Max_def]; exact hD1m.le))
  obtain ⟨s₂, hs₂⟩ := WithTop.ne_top_iff_exists.mp
    ((lambda22Two_ne_top_iff op tabHaldane_isInhibited).mpr (by rw [← D2Max_def]; exact hD2m.le))
  have hl₁₁_pos : 0 < l₁₁ := pos_of_lambda1_eq_coe hl₁₁.symm
  have hl₁₂_lt : l₁₂ < 60 := WithTop.coe_lt_coe.mp (hl₁₂ ▸ hl12_lt)
  have hs₂_gt : 150 < s₂ := by
    have hb2 := (btwn_lambda2Two_of_lt_D2Star tabHaldane_isInhibited hD).2
    rw [hs2, ← hs₂, WithTop.coe_lt_coe] at hb2; exact hb2
  have hs_lt : s₂ < s₁ := by
    have hc := (lambda2_chain_gt_half (op := op) tabHaldane_isInhibited (by linarith)
      (by rw [← D2Max_def]; exact hD2m)).2.2
    rw [← hs₁, ← hs₂, WithTop.coe_lt_coe] at hc; exact hc
  have hμ₁ : tabHaldane s₁ = op.D₁ :=
    (lambda22_coe_eq_iff tabHaldane_isInhibited).mp hs₁.symm |>.2
  have hμ₂ : tabHaldane s₂ = op.D₂ :=
    (lambda22_coe_eq_iff tabHaldane_isInhibited).mp hs₂.symm |>.2
  have h73 : 7 * tabHaldane s₁ = 3 * tabHaldane s₂ := by
    rw [hμ₁, hμ₂, op.D₁_def, op.D₂_def, hr1, hr2]; ring
  have hs₂_pos : 0 < s₂ := by linarith
  have hs₁_pos : 0 < s₁ := by linarith
  have hd1 : 0 < (928 / 100 : ℝ) + s₁ + s₁ ^ 2 / 256 := by positivity
  have hd2 : 0 < (928 / 100 : ℝ) + s₂ + s₂ ^ 2 / 256 := by positivity
  have h73_div : (7 * (74 / 100 * s₁)) / ((928 / 100 : ℝ) + s₁ + s₁ ^ 2 / 256) =
      (3 * (74 / 100 * s₂)) / ((928 / 100 : ℝ) + s₂ + s₂ ^ 2 / 256) := by
    simpa only [tabHaldane_def, haldaneGrowth_def, mul_div_assoc] using h73
  rw [div_eq_div_iff hd1.ne' hd2.ne'] at h73_div
  have hpoly : 7 * s₁ * ((928 / 100 : ℝ) + s₂ + s₂ ^ 2 / 256) =
      3 * s₂ * ((928 / 100 : ℝ) + s₁ + s₁ ^ 2 / 256) := by linarith
  have hdiff_id : (s₁ * s₂ / 256) * (3 * s₁ - 7 * s₂) =
      (928 / 100 : ℝ) * (7 * s₁ - 3 * s₂) + 4 * s₁ * s₂ := by linarith
  have hs1s2_pos : 0 < s₁ * s₂ := mul_pos hs₁_pos hs₂_pos
  have hquad : 4 * (s₁ * s₂) < (s₁ * s₂ / 256) * (3 * s₁ - 7 * s₂) := by nlinarith
  have hlin1 : 1024 < 3 * s₁ - 7 * s₂ := by
    have hmul : (4 : ℝ) * (s₁ * s₂) < ((3 * s₁ - 7 * s₂) / 256) * (s₁ * s₂) := by linarith
    have hlt := (mul_lt_mul_iff_left₀ hs1s2_pos).mp hmul
    linarith
  have hgap : 540 < s₁ - s₂ := by linarith
  rw [F22_def, F12_def, ← hl₁₁, ← hl₁₂, ← hs₁, ← hs₂, Fcurve_coe_coe, Fcurve_coe_coe,
    WithTop.coe_lt_coe, hs2]
  change l₁₂ + (4214 / 100 : ℝ) / (1165 / 10) * (s₂ - 150) <
    l₁₁ + (4214 / 100 : ℝ) / (1165 / 10) * (s₁ - 150)
  linarith

/-- **Figure `FigDO4` (`r = 7/10`, `S₂^{in} = 150`, `m₁ = 6/10`, Case 1)**: exact critical dilution
rate ordering, `\phi_1 > 0` discharge on `D ≤ D_2^m`, global curve dominance (`\lambda_1^2 < F_{12}`
and `F_{22} < F_{12}`), realized `TabRegDOJi` behaviors for all 20 regions `regionDO4 0`–`19`, and
pairwise disjointness. -/
theorem propstabstabDO1_item4_figDO4 {op : SerialOpParams}
    (hr : op.r = 7 / 10) (hs2 : op.s2In = 150) :
    IsCase1 tabHaldane (6 / 10) tabHaldanePeak ∧
      tabHaldanePeak < op.s2In ∧
      D2Star op tabHaldane < D2Max op tabHaldane tabHaldanePeak ∧
      D2Max op tabHaldane tabHaldanePeak < op.r₂ * (6 / 10) ∧
      op.r₂ * (6 / 10) < D1Star op tabHaldane ∧
      D1Star op tabHaldane < D1Max op tabHaldane tabHaldanePeak ∧
      D1Max op tabHaldane tabHaldanePeak < op.r₁ * (6 / 10) ∧
      (op.D ≤ D2Max op tabHaldane tabHaldanePeak →
        lambda1One op tabMonod06 (6 / 10) < (op.s1In : WithTop ℝ) →
        (0 : WithBot ℝ) < phi1 tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak) ∧
      (op.D < D2Max op tabHaldane tabHaldanePeak →
        lambda1Two op tabMonod06 (6 / 10) <
          F12 tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak) ∧
      (op.D < D2Star op tabHaldane →
        F22 tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak <
          F12 tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak) ∧
      (∀ k : Fin 20,
        op ∈ regionDO4 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak k →
        regionBehaviorJi tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak
          (regionIdxDO4 k)) ∧
      (∀ k₁ k₂ : Fin 20, k₁ ≠ k₂ →
        op ∈ regionDO4 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak k₁ →
        op ∈ regionDO4 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak k₂ → False) := by
  have hc1 := isCase1_tabHaldane_tabMonod06
  have hs2m : tabHaldanePeak < op.s2In := by linarith [tabHaldanePeak_bounds_do4.2]
  have hp := tabHaldane_peak_bounds
  have h150 := tabHaldane_150_bounds
  have hr1 : op.r₁ = 7 / 10 := by rw [op.r₁_def, hr]
  have hr2 : op.r₂ = 3 / 10 := by rw [op.r₂_def, hr]; norm_num
  have hD2s : D2Star op tabHaldane < D2Max op tabHaldane tabHaldanePeak := by
    rw [D2Star_def, D2Max_def, hr2, hs2]; linarith
  have hD2m : D2Max op tabHaldane tabHaldanePeak < op.r₂ * (6 / 10) := by
    rw [D2Max_def, hr2]; linarith
  have hm2 : op.r₂ * (6 / 10) < D1Star op tabHaldane := by
    rw [D1Star_def, hr1, hr2, hs2]; linarith
  have hD1s : D1Star op tabHaldane < D1Max op tabHaldane tabHaldanePeak := by
    rw [D1Star_def, D1Max_def, hr1, hs2]; linarith
  have hD1m : D1Max op tabHaldane tabHaldanePeak < op.r₁ * (6 / 10) := by
    rw [D1Max_def, hr1]; linarith
  refine ⟨hc1, hs2m, hD2s, hD2m, hm2, hD1s, hD1m,
    fun hD hl1 ↦ lemr3_phi1_pos tabMonod06_isMono tabHaldane_isInhibited hl1
      (by rw [← D2Max_def]; exact hD) hs2m,
    figDO4_lambda1Two_lt_F12 hr hs2,
    figDO4_F22_lt_F12 hr hs2,
    fun k hk ↦ regionBehaviorJi_of_mem_DO4 tabMonod06_isMono tabHaldane_isInhibited k hk,
    fun k₁ k₂ hne h1 h2 ↦
      pairwise_disjoint_DO4 tabMonod06_isMono tabHaldane_isInhibited hne h1 h2⟩

/-- **2D plane partition on `FigDO4`**: every point `op` with `r = 7 / 10`, `S_2^{in} = 150`
lying off the bifurcation lines `D ∈ {D_2^*, D_2^m, r_2 m_1, D_1^*, D_1^m}`, `S_1^{in} ∈
\{\lambda_1^1, \lambda_1^2, F_{22}, F_{12}\}`, and `\phi_2 = 0` belongs to a unique region
`regionDO4 k` (`k : Fin 20`). -/
theorem partition_DO4_figDO4 {op : SerialOpParams} (hr : op.r = 7 / 10) (hs2 : op.s2In = 150)
    (hD_ne : op.D ≠ D2Star op tabHaldane ∧ op.D ≠ D2Max op tabHaldane tabHaldanePeak ∧
      op.D ≠ op.r₂ * (6 / 10) ∧ op.D ≠ D1Star op tabHaldane ∧
      op.D ≠ D1Max op tabHaldane tabHaldanePeak)
    (hs1_ne : (op.s1In : WithTop ℝ) ≠ lambda1One op tabMonod06 (6 / 10) ∧
      (op.s1In : WithTop ℝ) ≠ lambda1Two op tabMonod06 (6 / 10) ∧
      (op.s1In : WithTop ℝ) ≠ F22 tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ∧
      (op.s1In : WithTop ℝ) ≠ F12 tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak)
    (hp2_ne : phi2 tabStoich op tabMonod06 tabHaldane (6 / 10) tabHaldanePeak ≠ (0 : WithBot ℝ)) :
    ∃! k : Fin 20, op ∈ regionDO4 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak k := by
  obtain ⟨_, hs2m, hD2s_2m, hD2m_m2, hm2_D1s, hD1s_1m, hD1m_m1, _, h12F, h22F, _, hdisj⟩ :=
    propstabstabDO1_item4_figDO4 (op := op) hr hs2
  have hr_gt : 1 / 2 < op.r := by linarith
  have hl11 := lt_or_gt_of_ne hs1_ne.1
  have hl12 := lt_or_gt_of_ne hs1_ne.2.1
  have hF22 := lt_or_gt_of_ne hs1_ne.2.2.1
  have hF12 := lt_or_gt_of_ne hs1_ne.2.2.2
  have hp2 := lt_or_gt_of_ne hp2_ne
  have hex : ∃ k : Fin 20,
      op ∈ regionDO4 tabStoich tabMonod06 tabHaldane (6 / 10) tabHaldanePeak k := by
    rcases lt_or_gt_of_ne hD_ne.1 with h1 | h1
    · have hDm2 := h1.trans (hD2s_2m.trans hD2m_m2)
      have hDm1 := hDm2.trans (r2_mul_lt_r1_mul tabMonod06_isMono hr_gt)
      have hF22_12 := h22F h1
      have hF22_gt := (propPositionCurv_two_lt (sc := tabStoich) tabMonod06_isMono
        tabHaldane_isInhibited hDm2 (by rw [← D2Star_def]; exact h1)).2
      have hl11_12 := lambda1One_lt_lambda1Two tabMonod06_isMono hr_gt hDm1
      rcases hl11 with hs1 | hs1
      · exact ⟨13, hr_gt, hs2m, h1, hs1⟩
      · rcases hl12 with hs2l | hs2l
        · have hlt := lt_min hs2l (hs2l.trans (hF22_gt.trans hF22_12))
          rcases hp2 with hp_lt | hp_gt
          · exact ⟨14, hr_gt, hs2m, lt_min hDm1 h1, hs1, hlt, hp_lt⟩
          · exact ⟨15, hr_gt, hs2m, lt_min hDm1 h1, hs1, hlt, hp_gt⟩
        · rcases hF22 with hs22 | hs22
          · have hlt := lt_min (hs22.trans hF22_12) hs22
            rcases hp2 with hp_lt | hp_gt
            · exact ⟨16, hr_gt, hs2m, lt_min hDm2 h1, hs2l, hlt, hp_lt⟩
            · exact ⟨17, hr_gt, hs2m, lt_min hDm2 h1, hs2l, hlt, hp_gt⟩
          · rcases hF12 with hs12 | hs12
            · exact ⟨18, hr_gt, hs2m, lt_min hDm2 h1, hs22, hs12⟩
            · exact ⟨19, hr_gt, hs2m, lt_min hDm2 h1, max_lt hs12 hs22⟩
    · rcases lt_or_gt_of_ne hD_ne.2.1 with h2 | h2
      · have hDm2 := h2.trans hD2m_m2
        have hDm1 := hDm2.trans (r2_mul_lt_r1_mul tabMonod06_isMono hr_gt)
        have h12_F := h12F h2
        rcases hl11 with hs1 | hs1
        · exact ⟨12, hr_gt, hs2m, ⟨h1, lt_min (h2.trans (hD2m_m2.trans hm2_D1s)) h2⟩, hs1⟩
        · rcases hl12 with hs2l | hs2l
          · exact ⟨11, hr_gt, hs2m,
              ⟨h1, lt_min hDm1 (lt_min (h2.trans (hD2m_m2.trans hm2_D1s)) h2)⟩,
              hs1, lt_min hs2l (hs2l.trans h12_F)⟩
          · rcases hF12 with hs12 | hs12
            · exact ⟨10, hr_gt, hs2m,
                ⟨h1, lt_min hDm2 (lt_min (h2.trans (hD2m_m2.trans hm2_D1s)) h2)⟩, hs2l, hs12⟩
            · exact ⟨9, hr_gt, hs2m,
                ⟨h1, lt_min hDm2 (lt_min (h2.trans (hD2m_m2.trans hm2_D1s)) h2)⟩,
                max_lt hs2l hs12⟩
      · rcases lt_or_gt_of_ne hD_ne.2.2.1 with h3 | h3
        · have hD1s := h3.trans hm2_D1s
          have hDm1 := h3.trans (r2_mul_lt_r1_mul tabMonod06_isMono hr_gt)
          rcases hl11 with hs1 | hs1
          · exact ⟨4, hr_gt, hs2m, ⟨h2, hD1s⟩, hs1⟩
          · rcases hl12 with hs2l | hs2l
            · rcases hF12 with hs12 | hs12
              · exact ⟨5, hr_gt, hs2m, ⟨h2, lt_min hDm1 hD1s⟩, hs1, lt_min hs2l hs12⟩
              · exact ⟨7, hr_gt, hs2m, ⟨h2, lt_min hDm1 hD1s⟩, hs12, hs2l⟩
            · rcases hF12 with hs12 | hs12
              · exact ⟨6, hr_gt, hs2m, ⟨h2, lt_min h3 hD1s⟩, hs2l, hs12⟩
              · exact ⟨8, hr_gt, hs2m, ⟨h2, lt_min h3 hD1s⟩, max_lt hs2l hs12⟩
        · have hl12_top : lambda1Two op tabMonod06 (6 / 10) = ⊤ :=
            (lambda1Two_eq_top_iff op tabMonod06_isMono).mpr h3.le
          have hs2l : (op.s1In : WithTop ℝ) < lambda1Two op tabMonod06 (6 / 10) :=
            hl12_top ▸ WithTop.coe_lt_top _
          rcases lt_or_gt_of_ne hD_ne.2.2.2.1 with h4 | h4
          · have hDm1 := h4.trans (hD1s_1m.trans hD1m_m1)
            rcases hl11 with hs1 | hs1
            · exact ⟨4, hr_gt, hs2m, ⟨h2, h4⟩, hs1⟩
            · rcases hF12 with hs12 | hs12
              · exact ⟨5, hr_gt, hs2m, ⟨h2, lt_min hDm1 h4⟩, hs1, lt_min hs2l hs12⟩
              · exact ⟨7, hr_gt, hs2m, ⟨h2, lt_min hDm1 h4⟩, hs12, hs2l⟩
          · rcases lt_or_gt_of_ne hD_ne.2.2.2.2 with h5 | h5
            · have hDm1 := h5.trans hD1m_m1
              rcases hl11 with hs1 | hs1
              · exact ⟨3, hr_gt, hs2m, ⟨max_lt (hD2m_m2.trans (hm2_D1s.trans h4)) h4, h5⟩, hs1⟩
              · exact ⟨2, hr_gt, hs2m, ⟨max_lt (hD2m_m2.trans (hm2_D1s.trans h4)) h4,
                  lt_min hDm1 h5⟩, hs1, hs2l⟩
            · by_cases hDm1 : op.D < op.r₁ * (6 / 10)
              · rcases hl11 with hs1 | hs1
                · exact ⟨0, hr_gt, hs2m, h5, hs1⟩
                · exact ⟨1, hr_gt, hs2m, ⟨h5, hDm1⟩, hs1, hs2l⟩
              · have hl11_top : lambda1One op tabMonod06 (6 / 10) = ⊤ :=
                  (lambda1One_eq_top_iff op tabMonod06_isMono).mpr (not_lt.mp hDm1)
                exact ⟨0, hr_gt, hs2m, h5, hl11_top ▸ WithTop.coe_lt_top _⟩
  obtain ⟨k, hk⟩ := hex
  exact ⟨k, hk, fun k' hk' ↦ by_contra fun hne ↦ hdisj k' k hne hk' hk⟩

end Papers.arxiv_2408_04984
