module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dor Tsur, Haim Permuter, "InfoMat: A Tool
   for the Analysis and Visualization Sequential Information Transfer", arXiv:2405.16463 (v1),
   https://arxiv.org/abs/2405.16463. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import Mathlib.Data.Matrix.Basic

/-!
# Sequential Information Measures and the Information Matrix (InfoMat)

Core definitions for sequential information transfer between two length-$m$ stochastic processes
$(X^m, Y^m)$ on a probability space $(\Omega, \mathcal{F}, P)$:

* `Papers.arxiv_2405_16463.seqPrefix` and `Papers.arxiv_2405_16463.seqWindow`: causal prefix
  vectors $X^r = (X_0, \dots, X_{r-1})$ and sliding history windows $X^{t-1}_{t-k}$ with automatic
  empty-prefix boundary handling (`Fin 0 → α`).
* `Papers.arxiv_2405_16463.infoMat` and `Papers.arxiv_2405_16463.infoMatReal`: the $m \times m$
  Information Matrix $\mathrm{I}^{X,Y}_{i,j} = I(X_i; Y_j \mid X^{i-1}, Y^{j-1})$.
* `Papers.arxiv_2405_16463.directedInfo` and `Papers.arxiv_2405_16463.delayedDirectedInfo`:
  Massey's directed information $I(X^m \to Y^m) = \sum_{i=1}^m I(X^i; Y_i \mid Y^{i-1})$ and
  $k$-step delayed directed information
  $I(\mathsf{D}^k \circ X^m \to Y^m) = \sum_{i=1}^m I(X^{i-k}; Y_i \mid Y^{i-1})$.
* `Papers.arxiv_2405_16463.transferEntropy`: Schreiber's transfer entropy
  $T^{X \to Y}_t(k, l) = I(X^{t-1}_{t-k}; Y_t \mid Y^{t-1}_{t-l})$.
* `Papers.arxiv_2405_16463.instantaneousInfo`: Amblard--Michel's instantaneous information
  $I_{\mathsf{inst}}(X^m, Y^m) = \sum_{i=1}^m I(X_i; Y_i \mid X^{i-1}, Y^{i-1})$.

## Source correspondence

* Section 1, Eq. (1) (`ISIT.tex:125-127` in `arXiv:2405.16463v1`): `directedInfo`.
* Section 1, Eq. (2) (`ISIT.tex:133-135` in `arXiv:2405.16463v1`): `transferEntropy`.
* Section 2, Eq. (3) (`ISIT.tex:157-159`, `185`, `202` in `arXiv:2405.16463v1`): `infoMat`,
  `infoMatReal`, `delayedDirectedInfo`, `instantaneousInfo`.

## Formalization notes

None in definitions; see `ConservationLaws.lean` and `README.md#formalization-notes` for
formalization notes on Propositions 1 and 3.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2405_16463

section SequenceIndexing

variable {Ω α : Type*} {m : ℕ}

/-- Causal prefix $X^r = (X_0, \dots, X_{\min(r, m) - 1})$ of a length-$m$ sequence `X`.
When `r = 0`, `Fin (min 0 m)` is `Fin 0`, so `seqPrefix X 0` is the unique constant map into the
empty tuple `Fin 0 → α`, encoding the empty past $X^0 = \emptyset$. -/
def seqPrefix (X : Fin m → Ω → α) (r : ℕ) (ω : Ω) : Fin (min r m) → α :=
  fun i ↦ X ⟨i.1, lt_of_lt_of_le i.2 (Nat.min_le_right r m)⟩ ω

/-- Pointwise evaluation of `seqPrefix`. -/
@[simp]
theorem seqPrefix_apply (X : Fin m → Ω → α) (r : ℕ) (ω : Ω) (i : Fin (min r m)) :
    seqPrefix X r ω i = X ⟨i.1, lt_of_lt_of_le i.2 (Nat.min_le_right r m)⟩ ω := by rfl

/-- Sliding history window $X^{b-1}_{a} = (X_a, \dots, X_{\min(b, m) - 1})$ of a length-$m$
sequence `X`. When `min b m ≤ a`, `Fin (min b m - a)` is `Fin 0`, giving the empty window. -/
def seqWindow (X : Fin m → Ω → α) (a b : ℕ) (ω : Ω) : Fin (min b m - a) → α :=
  fun i ↦ X ⟨a + i.1, by omega⟩ ω

/-- Pointwise evaluation of `seqWindow`. -/
@[simp]
theorem seqWindow_apply (X : Fin m → Ω → α) (a b : ℕ) (ω : Ω) (i : Fin (min b m - a)) :
    seqWindow X a b ω i = X ⟨a + i.1, by omega⟩ ω := by rfl

/-- Measurability of `seqPrefix` when each coordinate `X i` is a.e.-measurable. -/
theorem aemeasurable_seqPrefix [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
    {X : Fin m → Ω → α} (hX : ∀ i, AEMeasurable (X i) P) (r : ℕ) :
    AEMeasurable (seqPrefix X r) P :=
  AEMeasurable.of_eval fun _ ↦ hX _

/-- Measurability of `seqWindow` when each coordinate `X i` is a.e.-measurable. -/
theorem aemeasurable_seqWindow [MeasurableSpace Ω] [MeasurableSpace α] {P : Measure Ω}
    {X : Fin m → Ω → α} (hX : ∀ i, AEMeasurable (X i) P) (a b : ℕ) :
    AEMeasurable (seqWindow X a b) P :=
  AEMeasurable.of_eval fun _ ↦ hX _

/-- Measurability of `seqPrefix` when each coordinate `X i` is measurable. -/
theorem measurable_seqPrefix [MeasurableSpace Ω] [MeasurableSpace α]
    {X : Fin m → Ω → α} (hX : ∀ i, Measurable (X i)) (r : ℕ) :
    Measurable (seqPrefix X r) :=
  Measurable.of_eval fun _ ↦ hX _

/-- Measurability of `seqWindow` when each coordinate `X i` is measurable. -/
theorem measurable_seqWindow [MeasurableSpace Ω] [MeasurableSpace α]
    {X : Fin m → Ω → α} (hX : ∀ i, Measurable (X i)) (a b : ℕ) :
    Measurable (seqWindow X a b) :=
  Measurable.of_eval fun _ ↦ hX _

end SequenceIndexing

section InfoMatDefinitions

variable {Ω α β : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  {m : ℕ}

/-- The **Information Matrix (InfoMat)** $\mathrm{I}^{X,Y} \in [0, \infty]^{m \times m}$ of two
length-$m$ sequences `X` and `Y` under `P`, with `(i, j)` entry
$I_P(X_i; Y_j \mid X^{i-1}, Y^{j-1})$. -/
noncomputable def infoMat (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] : Matrix (Fin m) (Fin m) ℝ≥0∞ :=
  Matrix.of fun i j ↦
    condMutualInfoRV (X i) (Y j) (fun ω ↦ (seqPrefix X i.1 ω, seqPrefix Y j.1 ω)) P

/-- Definitional unfolding of `infoMat`. -/
theorem infoMat_def (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] :
    infoMat X Y P = Matrix.of fun i j ↦
      condMutualInfoRV (X i) (Y j) (fun ω ↦ (seqPrefix X i.1 ω, seqPrefix Y j.1 ω)) P := by rfl

/-- Entrywise evaluation of `infoMat`. -/
@[simp]
theorem infoMat_apply (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (i j : Fin m) :
    infoMat X Y P i j =
      condMutualInfoRV (X i) (Y j) (fun ω ↦ (seqPrefix X i.1 ω, seqPrefix Y j.1 ω)) P := by rfl

/-- The real-valued **Information Matrix** $\mathrm{I}^{X,Y} \in \mathbb{R}_{\ge 0}^{m \times m}$,
obtained by taking `ENNReal.toReal` entrywise on `infoMat`. -/
noncomputable def infoMatReal (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (infoMat X Y P i j).toReal

/-- Definitional unfolding of `infoMatReal`. -/
theorem infoMatReal_def (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] :
    infoMatReal X Y P = Matrix.of fun i j ↦ (infoMat X Y P i j).toReal := by rfl

/-- Entrywise evaluation of `infoMatReal`. -/
@[simp]
theorem infoMatReal_apply (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (i j : Fin m) :
    infoMatReal X Y P i j = (infoMat X Y P i j).toReal := by rfl

/-- Every entry of `infoMatReal` is nonnegative. -/
theorem infoMatReal_nonneg (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (i j : Fin m) :
    0 ≤ infoMatReal X Y P i j :=
  ENNReal.toReal_nonneg

/-- **Directed information** $I_P(X^m \to Y^m) = \sum_{i=1}^m I_P(X^i; Y_i \mid Y^{i-1})$
(Massey 1990). -/
noncomputable def directedInfo (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] : ℝ≥0∞ :=
  ∑ i : Fin m, condMutualInfoRV (seqPrefix X (i.1 + 1)) (Y i) (seqPrefix Y i.1) P

/-- Definitional unfolding of `directedInfo`. -/
theorem directedInfo_def (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] :
    directedInfo X Y P =
      ∑ i : Fin m, condMutualInfoRV (seqPrefix X (i.1 + 1)) (Y i) (seqPrefix Y i.1) P := by rfl

/-- **$k$-step time-delayed directed information**
$I_P(\mathsf{D}^k \circ X^m \to Y^m) = \sum_{i=1}^m I_P(X^{i-k}; Y_i \mid Y^{i-1})$.
For $i < k$ (0-based), `i.1 + 1 - k = 0` so `seqPrefix X 0` is constant and the summand
vanishes. -/
noncomputable def delayedDirectedInfo (k : ℕ) (X : Fin m → Ω → α) (Y : Fin m → Ω → β)
    (P : Measure Ω) [IsFiniteMeasure P] : ℝ≥0∞ :=
  ∑ i : Fin m, condMutualInfoRV (seqPrefix X (i.1 + 1 - k)) (Y i) (seqPrefix Y i.1) P

/-- Definitional unfolding of `delayedDirectedInfo`. -/
theorem delayedDirectedInfo_def (k : ℕ) (X : Fin m → Ω → α) (Y : Fin m → Ω → β)
    (P : Measure Ω) [IsFiniteMeasure P] :
    delayedDirectedInfo k X Y P =
      ∑ i : Fin m, condMutualInfoRV (seqPrefix X (i.1 + 1 - k)) (Y i) (seqPrefix Y i.1) P := by
  rfl

/-- Zero-delay directed information equals `directedInfo`. -/
@[simp]
theorem delayedDirectedInfo_zero (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] :
    delayedDirectedInfo 0 X Y P = directedInfo X Y P := by
  simp [delayedDirectedInfo_def, directedInfo_def]

/-- **Transfer entropy** $T^{X \to Y}_t(k, l) = I_P(X^{t-1}_{t-k}; Y_t \mid Y^{t-1}_{t-l})$
at 0-based target time `t : Fin m` with history lengths `k, l : ℕ` (Schreiber 2000). -/
noncomputable def transferEntropy (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (t : Fin m) (k l : ℕ) : ℝ≥0∞ :=
  condMutualInfoRV (seqWindow X (t.1 - k) t.1) (Y t) (seqWindow Y (t.1 - l) t.1) P

/-- Definitional unfolding of `transferEntropy`. -/
theorem transferEntropy_def (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (t : Fin m) (k l : ℕ) :
    transferEntropy X Y P t k l =
      condMutualInfoRV (seqWindow X (t.1 - k) t.1) (Y t) (seqWindow Y (t.1 - l) t.1) P := by
  rfl

/-- **Instantaneous information**
$I_{\mathsf{inst}}(X^m, Y^m) = \sum_{i=1}^m I_P(X_i; Y_i \mid X^{i-1}, Y^{i-1})$
(Amblard & Michel 2011). -/
noncomputable def instantaneousInfo (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] : ℝ≥0∞ :=
  ∑ i : Fin m,
    condMutualInfoRV (X i) (Y i) (fun ω ↦ (seqPrefix X i.1 ω, seqPrefix Y i.1 ω)) P

/-- Definitional unfolding of `instantaneousInfo`. -/
theorem instantaneousInfo_def (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] :
    instantaneousInfo X Y P = ∑ i : Fin m,
      condMutualInfoRV (X i) (Y i) (fun ω ↦ (seqPrefix X i.1 ω, seqPrefix Y i.1 ω)) P := by
  rfl

/-- Instantaneous information equals the matrix trace of `infoMat`. -/
theorem instantaneousInfo_eq_trace_infoMat (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] :
    instantaneousInfo X Y P = (infoMat X Y P).trace := by
  rfl

end InfoMatDefinitions

end Papers.arxiv_2405_16463
