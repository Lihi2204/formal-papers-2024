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

public import Papers.arxiv_2408_04984.RegionPredicates

/-!
# Steady-State Region Behaviors and Impossibility of Printed Typos

Defines all 70 steady-state existence and stability region behaviors `regionBehaviorJ0` through
`regionBehaviorJ69` (together with the indexed family `regionBehaviorJi`) directly on the 4D
reduced (`State4`) and 8D serial (`State8`) chemostat dynamics (`arXiv:2408.04984v1`,
`HFH-24-08-09.tex`, Section 5, Table 6 `\label{TabRegDOJi}`, lines 852–941).

## Formalization Notes

Five rows of Table 6 (`\label{TabRegDOJi}`, `arXiv:2408.04984v1`) contain cell entries that are
universally unsatisfiable for arbitrary `IsMonoGrowth μ₁ m₁` and `IsInhibitedGrowth μ₂ s₂m`:

1. **`\mathcal{J}_{28}`** (line 893): prints `U` in `\mathcal{E}_{02}^{01}` and
   `\mathcal{E}_{02}^{11}`
   while `\mathcal{E}_{01}^{01}` is absent (`S_2^{in} ≤ \lambda_2^{11} ≤ \lambda_2^{12}`).
   `regionBehaviorJ28` repairs those two cells to absent; `not_printedTabRegDOJi_J28` proves the
   printed row is universally impossible.
2. **`\mathcal{J}_{31}`** (line 896): prints `S` for both `\mathcal{E}_{10}^{10}` and
   `\mathcal{E}_{10}^{11}` while `\mathcal{E}_{10}^{12}` is absent, contradicting Hurwitz
   stability of `\mathcal{E}_{10}^{10}` (`\phi_1 < 0 \lor \phi_2 > 0`). `regionBehaviorJ31`
   repairs `\mathcal{E}_{10}^{10}` to `U` (Tan monostable); `not_printedTabRegDOJi_J31` proves
   the printed row is universally impossible.
3. **`\mathcal{J}_{37}` and `\mathcal{J}_{39}`** (lines 904, 906): print `U` for
   `\mathcal{E}_{00}^{11}` and `\mathcal{E}_{00}^{12}` despite `D > D_2^m` (and while
   `\mathcal{E}_{10}^{10}` exists with `\mathcal{E}_{10}^{12}` absent, violating
   `zero_lt_phi2_of_max_F22_lambda1One_lt`). `regionBehaviorJ37` and `regionBehaviorJ39` repair
   `\mathcal{E}_{00}^{11}` and `\mathcal{E}_{00}^{12}` to absent; `not_printedTabRegDOJi_J37`
   and `not_printedTabRegDOJi_J39` prove the printed rows are universally impossible.
4. **`\mathcal{J}_{48}`** (line 917): prints `U` for `\mathcal{E}_{00}^{10}` alongside `S` for
   `\mathcal{E}_{00}^{11}` and `U` for `\mathcal{E}_{00}^{12}`, whereas `\mathcal{E}_{00}^{11}`
   LES and `F_{22} < S_1^{in}` force `\mathcal{E}_{00}^{10}` to be LES. `regionBehaviorJ48`
   repairs `\mathcal{E}_{00}^{10}` to `S` (tristable); `not_printedTabRegDOJi_J48` proves the
   printed row is universally impossible.
-/

@[expose] public section

namespace Papers.arxiv_2408_04984

/-! ## 1. Explicit Steady-State Region Behaviors `regionBehaviorJ0`..`regionBehaviorJ69` -/

/-- Region `\mathcal{J}_{0}` (`S..............`, Cyan) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ0 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_LES sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Absent sc op μ₁ μ₂ m₁ ∧ E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{1}` (`U..S...........`, Grey) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ1 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_LES sc op μ₁ μ₂ m₁ ∧ E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{2}` (`UUUSSU.........`, Pink) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ2 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E00_02_Unstable sc op μ₁ μ₂ s₂m ∧ E00_10_LES sc op μ₁ μ₂ m₁ ∧ E00_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{3}` (`SSU............`, Plum) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ3 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_LES sc op μ₁ μ₂ ∧ E00_01_LES sc op μ₁ μ₂ s₂m ∧ E00_02_Unstable sc op μ₁ μ₂ s₂m ∧
    E00_10_Absent sc op μ₁ μ₂ m₁ ∧ E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{4}` (`US.............`, Yellow) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ4 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_LES sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Absent sc op μ₁ μ₂ m₁ ∧ E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{5}` (`UU.US..........`, Blue) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ5 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{6}` (`UU.UU.US.......`, Tan) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ6 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{7}` (`UU.UU.SSU......`, White) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ7 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧ E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E01_01_Absent sc op μ₁ μ₂ s₂m ∧
    E02_01_Absent sc op μ₁ μ₂ s₂m ∧ E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{8}` (`UU.SSU.........`, Pink) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ8 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_LES sc op μ₁ μ₂ m₁ ∧ E00_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{9}` (`UU.UUUSSU......`, White) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ9 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧
    E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{10}` (`UU.UUUSSUUUUUSU`, Magenta) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ10 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧
    E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{11}` (`UU.UU.SSUUUUUSU`, Magenta) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ11 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧ E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E01_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E02_01_Unstable sc op μ₁ μ₂ s₂m ∧ E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E02_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧
    E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{12}` (`UU.UU.US.UUUUSU`, Wheat) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ12 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{13}` (`UU.US....UUSU..`, Gold) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ13 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E01_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{14}` (`US.......SU....`, Turquoise) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ14 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_LES sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Absent sc op μ₁ μ₂ m₁ ∧ E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_LES sc op μ₁ μ₂ s₂m ∧ E02_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{15}` (`UU.......S.....`, Sienna) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ15 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Absent sc op μ₁ μ₂ m₁ ∧ E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_LES sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{16}` (`UU.UU....U.S...`, Green) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ16 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{17}` (`UU.UU.UU.U.U.S.`, Red) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ17 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{18}` (`UU.UU.US.U.U.SU`, Wheat) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ18 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{19}` (`UU.UU.SSUU.U.SU`, Magenta) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ19 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧ E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E01_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E02_01_Absent sc op μ₁ μ₂ s₂m ∧ E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧
    E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{20}` (`UU.UUUSSUU.U.SU`, Magenta) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ20 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧
    E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{21}` (`UU.UU.UUUU.U.S.`, Red) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ21 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{22}` (`UU.UUUUUUU.U.S.`, Red) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ22 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{23}` (`UU.UUU...U.S...`, Green) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ23 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{24}` (`UU.SSU...UUSU..`, Brown) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ24 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_LES sc op μ₁ μ₂ m₁ ∧ E00_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E01_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{25}` (`U..US..........`, Blue) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ25 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{26}` (`U..SSU.........`, Pink) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ26 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_LES sc op μ₁ μ₂ m₁ ∧ E00_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{27}` (`UU.UUUSSU....SU`, Magenta) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ27 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧
    E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{28}` (repaired) (`UU.UU.SSU....SU`, Magenta) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ28 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧ E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E01_01_Absent sc op μ₁ μ₂ s₂m ∧
    E02_01_Absent sc op μ₁ μ₂ s₂m ∧ E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧
    E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{29}` (`UU.UU.US.....SU`, Wheat) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ29 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{30}` (`UU.UU.UU.....S.`, Red) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ30 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{31}` (repaired, `UU.UU.US.......`, Tan) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ31 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{32}` (`U.....S........`, Violet) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ32 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Absent sc op μ₁ μ₂ m₁ ∧ E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{33}` (`U.....S..UU..SU`, Navy) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ33 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Absent sc op μ₁ μ₂ m₁ ∧ E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{34}` (`S........SU....`, Khaki) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ34 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_LES sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Absent sc op μ₁ μ₂ m₁ ∧ E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_LES sc op μ₁ μ₂ s₂m ∧ E02_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{35}` (`U........S.....`, Sienna) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ35 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Absent sc op μ₁ μ₂ m₁ ∧ E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_LES sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{36}` (`U.....U..U...S.`, Red) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ36 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Absent sc op μ₁ μ₂ m₁ ∧ E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{37}` (repaired) (`U..U..U..U.U.S.`, Red) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ37 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{38}` (`U.....S..U...SU`, Navy) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ38 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Absent sc op μ₁ μ₂ m₁ ∧ E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{39}` (repaired) (`U..U..S..U.U.SU`, Navy) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ39 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{40}` (`UUUUUUSSUU.U.SU`, Magenta) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ40 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E00_02_Unstable sc op μ₁ μ₂ s₂m ∧ E00_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E10_10_LES sc op μ₁ μ₂ m₁ ∧ E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E01_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E02_01_Absent sc op μ₁ μ₂ s₂m ∧ E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧
    E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{41}` (`UUUUUUUUUU.U.S.`, Red) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ41 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E00_02_Unstable sc op μ₁ μ₂ s₂m ∧ E00_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E10_10_Unstable sc op μ₁ μ₂ m₁ ∧ E10_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E01_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E02_01_Absent sc op μ₁ μ₂ s₂m ∧ E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧
    E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{42}` (`UUU...UUUU...S.`, Red) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ42 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E00_02_Unstable sc op μ₁ μ₂ s₂m ∧ E00_10_Absent sc op μ₁ μ₂ m₁ ∧
    E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E10_10_Unstable sc op μ₁ μ₂ m₁ ∧ E10_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E01_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E02_01_Absent sc op μ₁ μ₂ s₂m ∧ E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧
    E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{43}` (`UUU......S.....`, Sienna) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ43 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E00_02_Unstable sc op μ₁ μ₂ s₂m ∧ E00_10_Absent sc op μ₁ μ₂ m₁ ∧
    E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E10_10_Absent sc op μ₁ μ₂ m₁ ∧ E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E01_01_LES sc op μ₁ μ₂ s₂m ∧
    E02_01_Absent sc op μ₁ μ₂ s₂m ∧ E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{44}` (`UU....UU.U...S.`, Red) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ44 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Absent sc op μ₁ μ₂ m₁ ∧ E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{45}` (`UU....UUUU...S.`, Red) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ45 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Absent sc op μ₁ μ₂ m₁ ∧ E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{46}` (`UU.UU.UU.U.U.S.`, Red) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ46 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{47}` (`SSU......SU....`, Black) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ47 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_LES sc op μ₁ μ₂ ∧ E00_01_LES sc op μ₁ μ₂ s₂m ∧ E00_02_Unstable sc op μ₁ μ₂ s₂m ∧
    E00_10_Absent sc op μ₁ μ₂ m₁ ∧ E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_LES sc op μ₁ μ₂ s₂m ∧ E02_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{48}` (repaired, `UUUSSU...UUSU..`, Brown/Coral) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ48 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E00_02_Unstable sc op μ₁ μ₂ s₂m ∧ E00_10_LES sc op μ₁ μ₂ m₁ ∧ E00_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E01_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{49}` (`UUUUUUSSUUUUUSU`, Magenta) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ49 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E00_02_Unstable sc op μ₁ μ₂ s₂m ∧ E00_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E10_10_LES sc op μ₁ μ₂ m₁ ∧ E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E01_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E02_01_Unstable sc op μ₁ μ₂ s₂m ∧ E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E02_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧
    E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{50}` (`UU.UUUSSUUUUUSU`, Magenta) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ50 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧
    E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{51}` (`UU.UU.SSUUUUUSU`, Magenta) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ51 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧ E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E01_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E02_01_Unstable sc op μ₁ μ₂ s₂m ∧ E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E02_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧
    E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{52}` (`UU.UU.US.UUUUSU`, Wheat) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ52 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{53}` (`UU.SSU...UUSU..`, Coral) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ53 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_LES sc op μ₁ μ₂ m₁ ∧ E00_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E01_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{54}` (`UU.US....UUSU..`, Gold) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ54 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E01_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{55}` (`US.......SU....`, Turquoise) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ55 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_LES sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Absent sc op μ₁ μ₂ m₁ ∧ E00_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_LES sc op μ₁ μ₂ s₂m ∧ E02_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{56}` (`UU.UU....U.S...`, Green) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ56 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{57}` (`UU.UU.US.U.U.SU`, Wheat) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ57 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{58}` (`UU.UU.SSUU.U.SU`, Magenta) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ58 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧ E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E01_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E02_01_Absent sc op μ₁ μ₂ s₂m ∧ E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧
    E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{59}` (`UU.UUUSSUU.U.SU`, Magenta) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ59 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧
    E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{60}` (`UU.UU.SSU....SU`, Magenta) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ60 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧ E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E01_01_Absent sc op μ₁ μ₂ s₂m ∧
    E02_01_Absent sc op μ₁ μ₂ s₂m ∧ E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧
    E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{61}` (`UU.UU.US.....SU`, Wheat) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ61 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{62}` (`UU.UU.UU.....S.`, Red) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ62 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{63}` (`UU.UU.US.......`, Tan) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ63 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{64}` (`U..US..........`, Blue) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ64 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Absent sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{65}` (`U..UU.US.......`, Tan) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ65 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{66}` (`U..UU.UU.....S.`, Red) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ66 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{67}` (`U..UU.US.....SU`, Wheat) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ67 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{68}` (`U..UU.SSU....SU`, Magenta) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ68 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧ E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E01_01_Absent sc op μ₁ μ₂ s₂m ∧
    E02_01_Absent sc op μ₁ μ₂ s₂m ∧ E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧
    E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Region `\mathcal{J}_{69}` (`U..UUUSSU....SU`, Magenta) in `\label{TabRegDOJi}`. -/
def regionBehaviorJ69 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧
    E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Absent sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-! ## 2. Indexed Dispatcher `regionBehaviorJi` (`Fin 70`) -/

/-- Indexed dispatcher for the 70 steady-state behaviors `regionBehaviorJ0`..`regionBehaviorJ69`. -/
def regionBehaviorJi (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) (i : Fin 70) : Prop :=
  match i.val with
  | 0 => regionBehaviorJ0 sc op μ₁ μ₂ m₁ s₂m
  | 1 => regionBehaviorJ1 sc op μ₁ μ₂ m₁ s₂m
  | 2 => regionBehaviorJ2 sc op μ₁ μ₂ m₁ s₂m
  | 3 => regionBehaviorJ3 sc op μ₁ μ₂ m₁ s₂m
  | 4 => regionBehaviorJ4 sc op μ₁ μ₂ m₁ s₂m
  | 5 => regionBehaviorJ5 sc op μ₁ μ₂ m₁ s₂m
  | 6 => regionBehaviorJ6 sc op μ₁ μ₂ m₁ s₂m
  | 7 => regionBehaviorJ7 sc op μ₁ μ₂ m₁ s₂m
  | 8 => regionBehaviorJ8 sc op μ₁ μ₂ m₁ s₂m
  | 9 => regionBehaviorJ9 sc op μ₁ μ₂ m₁ s₂m
  | 10 => regionBehaviorJ10 sc op μ₁ μ₂ m₁ s₂m
  | 11 => regionBehaviorJ11 sc op μ₁ μ₂ m₁ s₂m
  | 12 => regionBehaviorJ12 sc op μ₁ μ₂ m₁ s₂m
  | 13 => regionBehaviorJ13 sc op μ₁ μ₂ m₁ s₂m
  | 14 => regionBehaviorJ14 sc op μ₁ μ₂ m₁ s₂m
  | 15 => regionBehaviorJ15 sc op μ₁ μ₂ m₁ s₂m
  | 16 => regionBehaviorJ16 sc op μ₁ μ₂ m₁ s₂m
  | 17 => regionBehaviorJ17 sc op μ₁ μ₂ m₁ s₂m
  | 18 => regionBehaviorJ18 sc op μ₁ μ₂ m₁ s₂m
  | 19 => regionBehaviorJ19 sc op μ₁ μ₂ m₁ s₂m
  | 20 => regionBehaviorJ20 sc op μ₁ μ₂ m₁ s₂m
  | 21 => regionBehaviorJ21 sc op μ₁ μ₂ m₁ s₂m
  | 22 => regionBehaviorJ22 sc op μ₁ μ₂ m₁ s₂m
  | 23 => regionBehaviorJ23 sc op μ₁ μ₂ m₁ s₂m
  | 24 => regionBehaviorJ24 sc op μ₁ μ₂ m₁ s₂m
  | 25 => regionBehaviorJ25 sc op μ₁ μ₂ m₁ s₂m
  | 26 => regionBehaviorJ26 sc op μ₁ μ₂ m₁ s₂m
  | 27 => regionBehaviorJ27 sc op μ₁ μ₂ m₁ s₂m
  | 28 => regionBehaviorJ28 sc op μ₁ μ₂ m₁ s₂m
  | 29 => regionBehaviorJ29 sc op μ₁ μ₂ m₁ s₂m
  | 30 => regionBehaviorJ30 sc op μ₁ μ₂ m₁ s₂m
  | 31 => regionBehaviorJ31 sc op μ₁ μ₂ m₁ s₂m
  | 32 => regionBehaviorJ32 sc op μ₁ μ₂ m₁ s₂m
  | 33 => regionBehaviorJ33 sc op μ₁ μ₂ m₁ s₂m
  | 34 => regionBehaviorJ34 sc op μ₁ μ₂ m₁ s₂m
  | 35 => regionBehaviorJ35 sc op μ₁ μ₂ m₁ s₂m
  | 36 => regionBehaviorJ36 sc op μ₁ μ₂ m₁ s₂m
  | 37 => regionBehaviorJ37 sc op μ₁ μ₂ m₁ s₂m
  | 38 => regionBehaviorJ38 sc op μ₁ μ₂ m₁ s₂m
  | 39 => regionBehaviorJ39 sc op μ₁ μ₂ m₁ s₂m
  | 40 => regionBehaviorJ40 sc op μ₁ μ₂ m₁ s₂m
  | 41 => regionBehaviorJ41 sc op μ₁ μ₂ m₁ s₂m
  | 42 => regionBehaviorJ42 sc op μ₁ μ₂ m₁ s₂m
  | 43 => regionBehaviorJ43 sc op μ₁ μ₂ m₁ s₂m
  | 44 => regionBehaviorJ44 sc op μ₁ μ₂ m₁ s₂m
  | 45 => regionBehaviorJ45 sc op μ₁ μ₂ m₁ s₂m
  | 46 => regionBehaviorJ46 sc op μ₁ μ₂ m₁ s₂m
  | 47 => regionBehaviorJ47 sc op μ₁ μ₂ m₁ s₂m
  | 48 => regionBehaviorJ48 sc op μ₁ μ₂ m₁ s₂m
  | 49 => regionBehaviorJ49 sc op μ₁ μ₂ m₁ s₂m
  | 50 => regionBehaviorJ50 sc op μ₁ μ₂ m₁ s₂m
  | 51 => regionBehaviorJ51 sc op μ₁ μ₂ m₁ s₂m
  | 52 => regionBehaviorJ52 sc op μ₁ μ₂ m₁ s₂m
  | 53 => regionBehaviorJ53 sc op μ₁ μ₂ m₁ s₂m
  | 54 => regionBehaviorJ54 sc op μ₁ μ₂ m₁ s₂m
  | 55 => regionBehaviorJ55 sc op μ₁ μ₂ m₁ s₂m
  | 56 => regionBehaviorJ56 sc op μ₁ μ₂ m₁ s₂m
  | 57 => regionBehaviorJ57 sc op μ₁ μ₂ m₁ s₂m
  | 58 => regionBehaviorJ58 sc op μ₁ μ₂ m₁ s₂m
  | 59 => regionBehaviorJ59 sc op μ₁ μ₂ m₁ s₂m
  | 60 => regionBehaviorJ60 sc op μ₁ μ₂ m₁ s₂m
  | 61 => regionBehaviorJ61 sc op μ₁ μ₂ m₁ s₂m
  | 62 => regionBehaviorJ62 sc op μ₁ μ₂ m₁ s₂m
  | 63 => regionBehaviorJ63 sc op μ₁ μ₂ m₁ s₂m
  | 64 => regionBehaviorJ64 sc op μ₁ μ₂ m₁ s₂m
  | 65 => regionBehaviorJ65 sc op μ₁ μ₂ m₁ s₂m
  | 66 => regionBehaviorJ66 sc op μ₁ μ₂ m₁ s₂m
  | 67 => regionBehaviorJ67 sc op μ₁ μ₂ m₁ s₂m
  | 68 => regionBehaviorJ68 sc op μ₁ μ₂ m₁ s₂m
  | _ => regionBehaviorJ69 sc op μ₁ μ₂ m₁ s₂m

/-! ## 3. Universal Impossibility of Un-Repaired Printed Rows `28, 31, 37, 39, 48` -/

/-- Un-repaired printed row `\mathcal{J}_{28}` (`UU.UU.SSU.U.USU`) from `\label{TabRegDOJi}`. -/
def printedTabRegDOJi_J28 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧ E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E10_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E01_01_Absent sc op μ₁ μ₂ s₂m ∧
    E02_01_Unstable sc op μ₁ μ₂ s₂m ∧ E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E02_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧
    E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Un-repaired printed row `\mathcal{J}_{31}` (`UU.UU.SS.......`) from `\label{TabRegDOJi}`. -/
def printedTabRegDOJi_J31 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧ E10_11_LES sc op μ₁ μ₂ m₁ s₂m ∧
    E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E01_01_Absent sc op μ₁ μ₂ s₂m ∧
    E02_01_Absent sc op μ₁ μ₂ s₂m ∧ E01_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Un-repaired printed row `\mathcal{J}_{37}` (`U..UUUU..U.U.S.`) from `\label{TabRegDOJi}`. -/
def printedTabRegDOJi_J37 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

/-- Un-repaired printed row `\mathcal{J}_{39}` (`U..UUUS..U.U.SU`) from `\label{TabRegDOJi}`. -/
def printedTabRegDOJi_J39 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Absent sc op μ₁ μ₂ s₂m ∧ E00_02_Absent sc op μ₁ μ₂ s₂m ∧
    E00_10_Unstable sc op μ₁ μ₂ m₁ ∧ E00_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E10_10_LES sc op μ₁ μ₂ m₁ ∧
    E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E01_01_Unstable sc op μ₁ μ₂ s₂m ∧ E02_01_Absent sc op μ₁ μ₂ s₂m ∧
    E01_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E02_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E11_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧ E12_11_Unstable sc op μ₁ μ₂ m₁ s₂m

/-- Un-repaired printed row `\mathcal{J}_{48}` (`UUUUSU...UUSU..`) from `\label{TabRegDOJi}`. -/
def printedTabRegDOJi_J48 (sc : StoichCoeffs) (op : SerialOpParams) (μ₁ μ₂ : ℝ → ℝ)
    (m₁ s₂m : ℝ) : Prop :=
  E00_00_Unstable sc op μ₁ μ₂ ∧ E00_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E00_02_Unstable sc op μ₁ μ₂ s₂m ∧ E00_10_Unstable sc op μ₁ μ₂ m₁ ∧
    E00_11_LES sc op μ₁ μ₂ m₁ s₂m ∧ E00_12_Unstable sc op μ₁ μ₂ m₁ s₂m ∧
    E10_10_Absent sc op μ₁ μ₂ m₁ ∧ E10_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E10_12_Absent sc op μ₁ μ₂ m₁ s₂m ∧ E01_01_Unstable sc op μ₁ μ₂ s₂m ∧
    E02_01_Unstable sc op μ₁ μ₂ s₂m ∧ E01_11_Stabilizable sc op μ₁ μ₂ m₁ s₂m ∧
    E02_11_Unstable sc op μ₁ μ₂ m₁ s₂m ∧ E11_11_Absent sc op μ₁ μ₂ m₁ s₂m ∧
    E12_11_Absent sc op μ₁ μ₂ m₁ s₂m

section Impossibility

variable {sc : StoichCoeffs} {op : SerialOpParams} {μ₁ μ₂ : ℝ → ℝ} {m₁ s₂m : ℝ}
  (h₁ : IsMonoGrowth μ₁ m₁) (h₂ : IsInhibitedGrowth μ₂ s₂m)
include h₁ h₂

/-- Universal impossibility of the un-repaired printed row `\mathcal{J}_{28}` (`\label{TabRegDOJi}`,
line 893): `\mathcal{E}_{02}^{01}` cannot exist while `\mathcal{E}_{01}^{01}` is absent. -/
theorem not_printedTabRegDOJi_J28 :
    ¬ printedTabRegDOJi_J28 sc op μ₁ μ₂ m₁ s₂m := by
  rintro ⟨-, -, -, -, -, -, -, -, -, h9, h10, -⟩
  have hl22 : lambda22One op μ₂ s₂m < (op.s2In : WithTop ℝ) :=
    (exists_isReducedEq_E02_01_iff h₁ h₂).mp h10.1
  have hl21 : lambda21One op μ₂ s₂m < (op.s2In : WithTop ℝ) :=
    lt_of_le_of_lt (by rw [lambda21One_def, lambda22One_def]; exact lambda21_le_lambda22 h₂ op.D₁)
      hl22
  exact h9 ((isReducedEq_eqE01_01_iff h₁ h₂).mpr hl21)

/-- Universal impossibility of the un-repaired printed row `\mathcal{J}_{31}` (`\label{TabRegDOJi}`,
line 896): `\mathcal{E}_{10}^{10}` and `\mathcal{E}_{10}^{11}` cannot both be LES when
`\mathcal{E}_{10}^{12}` is absent. -/
theorem not_printedTabRegDOJi_J31 :
    ¬ printedTabRegDOJi_J31 sc op μ₁ μ₂ m₁ s₂m := by
  rintro ⟨-, -, -, -, -, -, h6, h7, h8, -⟩
  have hl11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) :=
    (isReducedEq_eqE10_10_iff h₁ h₂).mp ⟨h6.1, h6.2.1, h6.2.2.1⟩
  have hphi1 : (0 : WithBot ℝ) < phi1 sc op μ₁ μ₂ m₁ s₂m :=
    ((isReducedEq_eqE10_11_iff h₁ h₂).mp ⟨h7.1, h7.2.1, h7.2.2.1, h7.2.2.2.1⟩).2
  have hhur := (isBranchLES_iff_isHurwitzStable h₁ h₂ h6.1).mp h6.2.2.2
  rcases ((isHurwitzStable_jacobian4D_E10_10_iff h₁ h₂ hl11).mp hhur).2 with hp1_neg | hp2_pos
  · exact lt_asymm hphi1 hp1_neg
  · exact h8 ((isReducedEq_eqE10_12_iff h₁ h₂).mpr ⟨hl11, hp2_pos⟩)

/-- Universal impossibility of the un-repaired printed row `\mathcal{J}_{37}` (`\label{TabRegDOJi}`,
line 904): `\mathcal{E}_{00}^{12}` and `\mathcal{E}_{10}^{10}` cannot coexist with
`\mathcal{E}_{10}^{12}` absent. -/
theorem not_printedTabRegDOJi_J37 :
    ¬ printedTabRegDOJi_J37 sc op μ₁ μ₂ m₁ s₂m := by
  rintro ⟨-, -, -, -, -, h5, h6, -, h8, -⟩
  have hF22 : F22 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) :=
    (max_lt_iff.mp ((isReducedEq_eqE00_12_iff h₁ h₂).mp ⟨h5.1, h5.2.1, h5.2.2.1⟩)).2
  have hl11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) :=
    (isReducedEq_eqE10_10_iff h₁ h₂).mp ⟨h6.1, h6.2.1, h6.2.2.1⟩
  exact h8 ((isReducedEq_eqE10_12_iff h₁ h₂).mpr
    ⟨hl11, zero_lt_phi2_of_max_F22_lambda1One_lt h₁ hl11 hF22⟩)

/-- Universal impossibility of the un-repaired printed row `\mathcal{J}_{39}` (`\label{TabRegDOJi}`,
line 906): `\mathcal{E}_{00}^{12}` and `\mathcal{E}_{10}^{10}` cannot coexist with
`\mathcal{E}_{10}^{12}` absent. -/
theorem not_printedTabRegDOJi_J39 :
    ¬ printedTabRegDOJi_J39 sc op μ₁ μ₂ m₁ s₂m := by
  rintro ⟨-, -, -, -, -, h5, h6, -, h8, -⟩
  have hF22 : F22 sc op μ₁ μ₂ m₁ s₂m < (op.s1In : WithTop ℝ) :=
    (max_lt_iff.mp ((isReducedEq_eqE00_12_iff h₁ h₂).mp ⟨h5.1, h5.2.1, h5.2.2.1⟩)).2
  have hl11 : lambda1One op μ₁ m₁ < (op.s1In : WithTop ℝ) :=
    (isReducedEq_eqE10_10_iff h₁ h₂).mp ⟨h6.1, h6.2.1, h6.2.2.1⟩
  exact h8 ((isReducedEq_eqE10_12_iff h₁ h₂).mpr
    ⟨hl11, zero_lt_phi2_of_max_F22_lambda1One_lt h₁ hl11 hF22⟩)

/-- Universal impossibility of the un-repaired printed row `\mathcal{J}_{48}` (`\label{TabRegDOJi}`,
line 917): `\mathcal{E}_{00}^{11}` LES and `\mathcal{E}_{00}^{12}` existing force
`\mathcal{E}_{00}^{10}` to be LES, refuting `\mathcal{E}_{00}^{10}` unstable. -/
theorem not_printedTabRegDOJi_J48 :
    ¬ printedTabRegDOJi_J48 sc op μ₁ μ₂ m₁ s₂m := by
  rintro ⟨-, -, -, h3, h4, h5, -⟩
  have hmax11 := (isReducedEq_eqE00_11_iff h₁ h₂).mp ⟨h4.1, h4.2.1, h4.2.2.1⟩
  obtain ⟨hl12, hF22⟩ := max_lt_iff.mp
    ((isReducedEq_eqE00_12_iff h₁ h₂).mp ⟨h5.1, h5.2.1, h5.2.2.1⟩)
  have hhur11 := (isBranchLES_iff_isHurwitzStable h₁ h₂ h4.1).mp h4.2.2.2
  obtain ⟨hs1, hs21, -⟩ := (isHurwitzStable_jacobian4D_E00_11_iff h₁ h₂ hmax11).mp hhur11
  have hles10 := isLES_E00_10_of_cond h₁ h₂ hl12 hs1 hs21
    ((e00_10_lower_cond_iff h₂ hl12).mpr (Or.inr (Or.inr hF22)))
  exact not_isBranchLES_and_isBranchUnstable ⟨hles10, h3.2.2⟩

end Impossibility

end Papers.arxiv_2408_04984
