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

public import Papers.arxiv_2405_16463.Defs
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInfo
public import PaperLib.InformationTheory.KullbackLeibler.ConditionalMutualInformation
public import PaperLib.InformationTheory.KullbackLeibler.MutualInformation

/-!
# InfoMat Decompositions and Information Conservation Laws

Matrix decompositions, conservation laws, and chain rules for sequential information transfer
between two length-$m$ processes $(X^m, Y^m)$ on a probability space $(\Omega, \mathcal{F}, P)$:

* `Papers.arxiv_2405_16463.infoMat_transpose` and
  `Papers.arxiv_2405_16463.mutualInfoRV_seqPrefix_eq_sum_infoMat`: transpose symmetry
  $\mathrm{I}^{X,Y}_{i,j} = \mathrm{I}^{Y,X}_{j,i}$ and the total mutual-information decomposition
  $I(X^m; Y^m) = \sum_{i,j} \mathrm{I}^{X,Y}_{i,j}$.
* `Papers.arxiv_2405_16463.directedInfo_eq_sum_upperTri_infoMat` and
  `Papers.arxiv_2405_16463.delayedDirectedInfo_eq_sum_shiftedUpperTri_infoMat`: upper-triangular
  and $k$-shifted upper-triangular matrix characterizations of directed information and
  $k$-step delayed directed information.
* `Papers.arxiv_2405_16463.massey_conservation` and
  `Papers.arxiv_2405_16463.amblard_michel_conservation`: Massey's conservation law
  $I(X^m; Y^m) = I(X^m \to Y^m) + I(\mathsf{D}^1 \circ Y^m \to X^m)$ and the Amblard--Michel
  conservation law
  $I(X^m; Y^m) = I(\mathsf{D}^1 \circ X^m \to Y^m) + I(\mathsf{D}^1 \circ Y^m \to X^m) +
  I_{\mathsf{inst}}(X^m, Y^m)$.
* `Papers.arxiv_2405_16463.delayedDirectedInfo_one_eq_sum_transferEntropy`,
  `Papers.arxiv_2405_16463.delayedDirectedInfo_eq_sum_shifted_cmi`, and
  `Papers.arxiv_2405_16463.counterexample_prop_di_via_te`: transfer-entropic decomposition of
  one-step delayed directed information, the corrected column decomposition for general
  $1 \le k \le m$, and a `Bool`-valued counterexample for $m = 3, k = 2$.
* `Papers.arxiv_2405_16463.te_conservation`: conservation of transfer entropy decomposing
  $I(X^m; Y^m)$ into forward and backward transfer entropies plus instantaneous information.
* `Papers.arxiv_2405_16463.delayedDirectedInfo_chain_rule`,
  `Papers.arxiv_2405_16463.directedInfo_eq_instantaneousInfo_add_delayedDirectedInfo_one`, and
  `Papers.arxiv_2405_16463.counterexample_prop_di_chain_rule`: corrected $k$-step delayed
  directed-information chain rule via the $k$-th superdiagonal of `infoMat`, its $k = 0$
  specialization $I(X^m \to Y^m) = I_{\mathsf{inst}}(X^m, Y^m) + I(\mathsf{D}^1 \circ X^m \to Y^m)$,
  and a `Bool`-valued counterexample for $m = 2, k = 0$.

## Source correspondence

* Section 2, equations (3)–(8) (`ISIT.tex:154-213` in `arXiv:2405.16463v1`): `infoMat_transpose`,
  `mutualInfoRV_seqPrefix_eq_sum_infoMat`, `directedInfo_eq_sum_upperTri_infoMat`,
  `delayedDirectedInfo_eq_sum_shiftedUpperTri_infoMat`, `massey_conservation`,
  `amblard_michel_conservation`.
* Proposition 1 (`ISIT.tex:220-247`):
  `delayedDirectedInfo_one_eq_sum_transferEntropy`, `delayedDirectedInfo_eq_sum_shifted_cmi`,
  `counterexample_prop_di_via_te`.
* Proposition 2 (`ISIT.tex:251-255`, `681-700`): `te_conservation`.
* Proposition 3 (`ISIT.tex:256-261`, `702-708`):
  `delayedDirectedInfo_chain_rule`, `directedInfo_eq_instantaneousInfo_add_delayedDirectedInfo_one`,
  `counterexample_prop_di_chain_rule`.

## Formalization notes

* **Proposition 1 (`ISIT.tex:223`)**: The paper states
  $I(\mathsf{D}^k \circ X^m \to Y^m) = \sum_{i=1}^{m-k} T^{X \to Y}_{i+1}(i, i)$ for all
  $1 \le k \le m$. This holds for $k = 1$, where $T^{X \to Y}_{i+1}(i, i) = I(X^i; Y_{i+1} \mid
  Y^i)$, but fails for $k \ge 2$ because the target time and $Y$-history window are unshifted, and
  moreover Schreiber's contiguous-window transfer entropy $T^{X \to Y}_{i+k}(i, i+k-1) =
  I(X^{i+k-1}_k; Y_{i+k} \mid Y^{i+k-1})$ conditions on recent $X$-symbols rather than the
  delayed prefix $X^i$. We prove the $k = 1$ identity, the exact general identity
  $I(\mathsf{D}^k \circ X^m \to Y^m) = \sum_{i=0}^{m-k-1} I(X^{i+1}; Y_{i+k} \mid Y^{i+k})$, and
  an explicit `Bool`-valued counterexample for $m = 3, k = 2$.
* **Proposition 3 (`ISIT.tex:259`)**: The paper writes
  $I(\mathsf{D}^k \circ X^m \to Y^m) = I(\mathsf{D}^{k+1} \circ X^m \to Y^m) + \sum_{i=1}^m
  I(X_{i-k}; Y_i \mid Y^{i-1})$, omitting $X^{i-k-1}$ in the conditioning. The $k$-th superdiagonal
  entries $\mathrm{I}^{X,Y}_{i-k, i} = I(X_{i-k}; Y_i \mid X^{i-k-1}, Y^{i-1})$ require
  conditioning on $X^{i-k-1}$ as well (matching Eq. (14) for $k = 0$). We
  prove the corrected identity `delayedDirectedInfo_chain_rule` and give a `Bool`-valued
  counterexample for $m = 2, k = 0$.
-/

public section

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2405_16463

section PrefixAndMatrixDecompositions

variable {Ω α β : Type*} [MeasurableSpace Ω]
  [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
  [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
  {m : ℕ}

/-- Measurable equivalence splitting an `(r + 1)`-prefix (`r < m`) into the `r`-prefix and the
`r`-th coordinate. -/
private def equivPrefixSucc (γ : Type*) [MeasurableSpace γ] {m r : ℕ} (hr : r < m) :
    (Fin (min (r + 1) m) → γ) ≃ᵐ (Fin (min r m) → γ) × γ where
  toEquiv :=
    { toFun := fun v ↦ (fun i : Fin (min r m) ↦ v ⟨i.1, by omega⟩, v ⟨r, by omega⟩)
      invFun := fun p j ↦ if hj : j.1 < min r m then p.1 ⟨j.1, hj⟩ else p.2
      left_inv := fun v ↦ by
        funext j; dsimp only; split_ifs with hj
        · rfl
        · have hidx : (⟨r, by omega⟩ : Fin (min (r + 1) m)) = j := by ext; dsimp; omega
          rw [hidx]
      right_inv := fun ⟨u, a⟩ ↦ by
        ext i
        · dsimp only; split_ifs with h
          · rfl
          · exact absurd i.2 h
        · dsimp only; split_ifs with h
          · omega
          · rfl }
  measurable_toFun :=
    (Measurable.of_eval fun _ ↦ measurable_pi_apply _).prodMk (measurable_pi_apply _)
  measurable_invFun := by
    refine Measurable.of_eval fun j ↦ ?_
    change Measurable fun p : (Fin (min r m) → γ) × γ ↦
      if hj : j.1 < min r m then p.1 ⟨j.1, hj⟩ else p.2
    split_ifs with hj
    · exact (measurable_pi_apply _).comp measurable_fst
    · exact measurable_snd

/-- Measurable equivalence identifying a full prefix `Fin (min m m) → γ` with `Fin m → γ`. -/
private def equivPrefixFull (γ : Type*) [MeasurableSpace γ] (m : ℕ) :
    (Fin (min m m) → γ) ≃ᵐ (Fin m → γ) where
  toEquiv :=
    { toFun := fun v i ↦ v ⟨i.1, by omega⟩
      invFun := fun u i ↦ u ⟨i.1, by omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  measurable_toFun := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun _ ↦ measurable_pi_apply _

private def emptyPrefix (γ : Type*) (m : ℕ) : Fin (min 0 m) → γ := fun i ↦ Fin.elim0 i

omit [MeasurableSpace Ω] in
private lemma seqPrefix_zero_eq_const {γ : Type*} (X : Fin m → Ω → γ) :
    seqPrefix X 0 = fun _ ↦ emptyPrefix γ m := by
  funext ω i; exact Fin.elim0 i

private lemma condMutualInfoRV_seqPrefix_zero_left {γ : Type*} [MeasurableSpace γ]
    (X : Fin m → Ω → α) {W : Ω → β} {U : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hW : AEMeasurable W P) (hU : AEMeasurable U P) :
    condMutualInfoRV (seqPrefix X 0) W U P = 0 := by
  rw [seqPrefix_zero_eq_const]; exact condMutualInfoRV_const_left (emptyPrefix α m) hW hU

private lemma condMutualInfoRV_seqPrefix_zero_right {γ : Type*} [MeasurableSpace γ]
    {W : Ω → α} (Y : Fin m → Ω → β) {U : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hW : AEMeasurable W P) (hU : AEMeasurable U P) :
    condMutualInfoRV W (seqPrefix Y 0) U P = 0 := by
  rw [seqPrefix_zero_eq_const]; exact condMutualInfoRV_const_right (emptyPrefix β m) hW hU

private lemma condMutualInfoRV_seqPrefix_succ_left {γ : Type*} [MeasurableSpace γ]
    {r : ℕ} (hr : r < m) (X : Fin m → Ω → α) {W : Ω → β} {U : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hW : AEMeasurable W P) (hU : AEMeasurable U P) :
    condMutualInfoRV (seqPrefix X (r + 1)) W U P =
      condMutualInfoRV (seqPrefix X r) W U P +
        condMutualInfoRV (X ⟨r, hr⟩) W (fun ω ↦ (seqPrefix X r ω, U ω)) P := by
  have heq : equivPrefixSucc α hr ∘ seqPrefix X (r + 1) =
      fun ω ↦ (seqPrefix X r ω, X ⟨r, hr⟩ ω) := by
    funext ω; refine Prod.ext (funext fun i ↦ ?_) ?_ <;> simp [equivPrefixSucc]
  have h1 := condMutualInfoRV_comp_equiv (equivPrefixSucc α hr) (MeasurableEquiv.refl β)
    (aemeasurable_seqPrefix hX (r + 1)) hW hU
  change condMutualInfoRV (equivPrefixSucc α hr ∘ seqPrefix X (r + 1)) W U P =
    condMutualInfoRV (seqPrefix X (r + 1)) W U P at h1
  rw [heq] at h1
  rw [← h1, condMutualInfoRV_comm ((aemeasurable_seqPrefix hX r).prodMk (hX ⟨r, hr⟩)) hW hU,
    condMutualInfoRV_prod_right_eq_add hW (aemeasurable_seqPrefix hX r) (hX ⟨r, hr⟩) hU,
    condMutualInfoRV_comm hW (aemeasurable_seqPrefix hX r) hU,
    condMutualInfoRV_comm hW (hX ⟨r, hr⟩) ((aemeasurable_seqPrefix hX r).prodMk hU)]

private lemma condMutualInfoRV_seqPrefix_succ_right {γ : Type*} [MeasurableSpace γ]
    {W : Ω → α} {r : ℕ} (hr : r < m) (Y : Fin m → Ω → β) {U : Ω → γ} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hW : AEMeasurable W P) (hY : ∀ j, AEMeasurable (Y j) P) (hU : AEMeasurable U P) :
    condMutualInfoRV W (seqPrefix Y (r + 1)) U P =
      condMutualInfoRV W (seqPrefix Y r) U P +
        condMutualInfoRV W (Y ⟨r, hr⟩) (fun ω ↦ (seqPrefix Y r ω, U ω)) P := by
  have heq : equivPrefixSucc β hr ∘ seqPrefix Y (r + 1) =
      fun ω ↦ (seqPrefix Y r ω, Y ⟨r, hr⟩ ω) := by
    funext ω; refine Prod.ext (funext fun i ↦ ?_) ?_ <;> simp [equivPrefixSucc]
  have h1 := condMutualInfoRV_comp_equiv (MeasurableEquiv.refl α) (equivPrefixSucc β hr)
    hW (aemeasurable_seqPrefix hY (r + 1)) hU
  change condMutualInfoRV W (equivPrefixSucc β hr ∘ seqPrefix Y (r + 1)) U P =
    condMutualInfoRV W (seqPrefix Y (r + 1)) U P at h1
  rw [heq] at h1
  rw [← h1, condMutualInfoRV_prod_right_eq_add hW (aemeasurable_seqPrefix hY r) (hY ⟨r, hr⟩) hU]

private lemma mutualInfoRV_seqPrefix_succ_left
    {r : ℕ} (hr : r < m) (X : Fin m → Ω → α) {W : Ω → β} {P : Measure Ω}
    [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hW : AEMeasurable W P) :
    mutualInfoRV (seqPrefix X (r + 1)) W P =
      mutualInfoRV (seqPrefix X r) W P + condMutualInfoRV (X ⟨r, hr⟩) W (seqPrefix X r) P := by
  rw [← condMutualInfoRV_const_cond () (aemeasurable_seqPrefix hX (r + 1)) hW,
    ← condMutualInfoRV_const_cond () (aemeasurable_seqPrefix hX r) hW,
    condMutualInfoRV_seqPrefix_succ_left hr X hX hW aemeasurable_const]
  congr 1
  exact condMutualInfoRV_comp_cond_equiv
    (MeasurableEquiv.prodPUnit.symm : (Fin (min r m) → α) ≃ᵐ _)
    (hX ⟨r, hr⟩) hW (aemeasurable_seqPrefix hX r)

/-- **Transpose symmetry of the Information Matrix**:
$\mathrm{I}^{X,Y}_{i,j} = \mathrm{I}^{Y,X}_{j,i}$ (`ISIT.tex:158`). -/
theorem infoMat_transpose (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P)
    (i j : Fin m) :
    infoMat X Y P i j = infoMat Y X P j i := by
  simp only [infoMat_apply]
  rw [condMutualInfoRV_comm (hX i) (hY j)
    ((aemeasurable_seqPrefix hX i.1).prodMk (aemeasurable_seqPrefix hY j.1))]
  exact (condMutualInfoRV_comp_cond_equiv (MeasurableEquiv.prodComm)
    (hY j) (hX i) ((aemeasurable_seqPrefix hX i.1).prodMk (aemeasurable_seqPrefix hY j.1))).symm

/-- Matrix transpose identity `Matrix.transpose (infoMat X Y P) = infoMat Y X P`. -/
theorem infoMat_transpose_eq (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P) :
    Matrix.transpose (infoMat X Y P) = infoMat Y X P := by
  ext i j; exact infoMat_transpose X Y P hX hY j i

/-- Transpose symmetry of the real-valued Information Matrix `infoMatReal`. -/
theorem infoMatReal_transpose (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω)
    [IsFiniteMeasure P] (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P)
    (i j : Fin m) :
    infoMatReal X Y P i j = infoMatReal Y X P j i := by
  rw [infoMatReal_apply, infoMatReal_apply, infoMat_transpose X Y P hX hY i j]

/-- Partial row sum of `infoMat`: for $r \le m$,
$I(X_i; Y^r \mid X^{i-1}) = \sum_{j=0}^{r-1} \mathrm{I}^{X,Y}_{i,j}$. -/
theorem condMutualInfoRV_seqPrefix_right_eq_sum_infoMat
    (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P)
    (i : Fin m) {r : ℕ} (hr : r ≤ m) :
    condMutualInfoRV (X i) (seqPrefix Y r) (seqPrefix X i.1) P =
      ∑ j : Fin r, infoMat X Y P i ⟨j.1, lt_of_lt_of_le j.2 hr⟩ := by
  induction r with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.sum_empty]
    exact condMutualInfoRV_seqPrefix_zero_right Y (hX i) (aemeasurable_seqPrefix hX i.1)
  | succ r ih =>
    have hrm : r < m := Nat.lt_of_succ_le hr
    rw [condMutualInfoRV_seqPrefix_succ_right hrm Y (hX i) hY (aemeasurable_seqPrefix hX i.1),
      ih (Nat.le_of_lt hrm), Fin.sum_univ_castSucc]
    congr 1
    have hswap := condMutualInfoRV_comp_cond_equiv (MeasurableEquiv.prodComm)
      (hX i) (hY ⟨r, hrm⟩) ((aemeasurable_seqPrefix hY r).prodMk (aemeasurable_seqPrefix hX i.1))
    simp only [Fin.val_last, infoMat_apply]
    exact hswap.symm

/-- **Chain rule for mutual information via InfoMat** (eqs. (3)–(4), `ISIT.tex:162`):
$I(X^m; Y^m) = \sum_{i=1}^m \sum_{j=1}^m \mathrm{I}^{X,Y}_{i,j}$. -/
theorem mutualInfoRV_seqPrefix_eq_sum_infoMat
    (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P) :
    mutualInfoRV (seqPrefix X m) (seqPrefix Y m) P =
      ∑ i : Fin m, ∑ j : Fin m, infoMat X Y P i j := by
  have hprefix : ∀ (r : ℕ) (hr : r ≤ m),
      mutualInfoRV (seqPrefix X r) (seqPrefix Y m) P =
        ∑ i : Fin r,
          condMutualInfoRV (X ⟨i.1, lt_of_lt_of_le i.2 hr⟩) (seqPrefix Y m)
            (seqPrefix X i.1) P := by
    intro r
    induction r with
    | zero =>
      intro _
      rw [← condMutualInfoRV_const_cond () (aemeasurable_seqPrefix hX 0)
        (aemeasurable_seqPrefix hY m),
        condMutualInfoRV_seqPrefix_zero_left X (aemeasurable_seqPrefix hY m)
          aemeasurable_const]
      simp
    | succ r ih =>
      intro hr
      have hrm : r < m := Nat.lt_of_succ_le hr
      rw [mutualInfoRV_seqPrefix_succ_left hrm X hX (aemeasurable_seqPrefix hY m),
        ih (Nat.le_of_lt hrm), Fin.sum_univ_castSucc]
      rfl
  rw [hprefix m le_rfl]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simpa using condMutualInfoRV_seqPrefix_right_eq_sum_infoMat X Y P hX hY i le_rfl

/-- Unconditional mutual information of the full sequences `(fun ω i ↦ X i ω)` and
`(fun ω j ↦ Y j ω)` equals the sum of all entries of `infoMat`. -/
theorem mutualInfoRV_eq_sum_infoMat
    (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P) :
    mutualInfoRV (fun ω i ↦ X i ω) (fun ω j ↦ Y j ω) P =
      ∑ i : Fin m, ∑ j : Fin m, infoMat X Y P i j := by
  have h1 := condMutualInfoRV_comp_equiv (equivPrefixFull α m) (equivPrefixFull β m)
    (aemeasurable_seqPrefix hX m) (aemeasurable_seqPrefix hY m)
    (aemeasurable_const (b := ()))
  have heqX : equivPrefixFull α m ∘ seqPrefix X m = fun ω i ↦ X i ω := by
    funext ω i; simp [equivPrefixFull]
  have heqY : equivPrefixFull β m ∘ seqPrefix Y m = fun ω j ↦ Y j ω := by
    funext ω j; simp [equivPrefixFull]
  rw [heqX, heqY,
    condMutualInfoRV_const_cond () (AEMeasurable.of_eval hX) (AEMeasurable.of_eval hY),
    condMutualInfoRV_const_cond () (aemeasurable_seqPrefix hX m)
      (aemeasurable_seqPrefix hY m)] at h1
  rw [h1, mutualInfoRV_seqPrefix_eq_sum_infoMat X Y P hX hY]

/-- **$k$-step delayed directed information as the $k$-shifted upper triangle of `infoMat`**
(`ISIT.tex:185-186`):
$I(\mathsf{D}^k \circ X^m \to Y^m) = \sum_{i,j : i + k \le j} \mathrm{I}^{X,Y}_{i,j}$. -/
theorem delayedDirectedInfo_eq_sum_shiftedUpperTri_infoMat (k : ℕ)
    (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P) :
    delayedDirectedInfo k X Y P =
      ∑ i : Fin m, ∑ j : Fin m, if i.1 + k ≤ j.1 then infoMat X Y P i j else 0 := by
  rw [delayedDirectedInfo_def]
  have hterm : ∀ j : Fin m,
      condMutualInfoRV (seqPrefix X (j.1 + 1 - k)) (Y j) (seqPrefix Y j.1) P =
        ∑ i : Fin m, if i.1 + k ≤ j.1 then infoMat X Y P i j else 0 := by
    intro j
    have hr : j.1 + 1 - k ≤ m := by have := j.2; omega
    rw [condMutualInfoRV_comm (aemeasurable_seqPrefix hX _) (hY j) (aemeasurable_seqPrefix hY j.1),
      condMutualInfoRV_seqPrefix_right_eq_sum_infoMat Y X P hY hX j hr]
    have htr : ∀ r : Fin (j.1 + 1 - k),
        infoMat Y X P j ⟨r.1, lt_of_lt_of_le r.2 hr⟩ =
          infoMat X Y P ⟨r.1, lt_of_lt_of_le r.2 hr⟩ j := fun r ↦
      infoMat_transpose Y X P hY hX j ⟨r.1, lt_of_lt_of_le r.2 hr⟩
    simp_rw [htr]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun (r : Fin (j.1 + 1 - k)) _ ↦
        (⟨r.1, lt_of_lt_of_le r.2 hr⟩ : Fin m))
      (fun r _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        dsimp only; have := r.2; have := hr; omega⟩)
      (fun r₁ _ r₂ _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      (fun i hi ↦ ?_)
      (fun _ _ ↦ rfl)
    have hik : i.1 + k ≤ j.1 := (Finset.mem_filter.mp hi).2
    exact ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩
  simp_rw [hterm]
  exact Finset.sum_comm

/-- **Directed information as the upper triangle (including diagonal) of `infoMat`**
(`\label{eq:di_infomat}`, eq. (4), `ISIT.tex:171-179`):
$I(X^m \to Y^m) = \sum_{i \le j} \mathrm{I}^{X,Y}_{i,j}$. -/
theorem directedInfo_eq_sum_upperTri_infoMat
    (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P) :
    directedInfo X Y P =
      ∑ i : Fin m, ∑ j : Fin m, if i ≤ j then infoMat X Y P i j else 0 := by
  rw [← delayedDirectedInfo_zero, delayedDirectedInfo_eq_sum_shiftedUpperTri_infoMat 0 X Y P hX hY]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hiff : i.1 + 0 ≤ j.1 ↔ i ≤ j := Iff.rfl
  simp only [hiff]

/-- **Massey's conservation law** (`\label{eq:conservation_massey_infomat}`, eq. (5),
`ISIT.tex:182-184`):
$I(X^m; Y^m) = I(X^m \to Y^m) + I(\mathsf{D}^1 \circ Y^m \to X^m)$. -/
theorem massey_conservation
    (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P) :
    mutualInfoRV (seqPrefix X m) (seqPrefix Y m) P =
      directedInfo X Y P + delayedDirectedInfo 1 Y X P := by
  rw [mutualInfoRV_seqPrefix_eq_sum_infoMat X Y P hX hY,
    directedInfo_eq_sum_upperTri_infoMat X Y P hX hY,
    delayedDirectedInfo_eq_sum_shiftedUpperTri_infoMat 1 Y X P hY hX]
  rw [Finset.sum_comm (f := fun j i ↦ if j.1 + 1 ≤ i.1 then infoMat Y X P j i else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [infoMat_transpose Y X P hY hX j i]
  by_cases hij : i ≤ j
  · have hnot : ¬ (j.1 + 1 ≤ i.1) := by have : i.1 ≤ j.1 := hij; omega
    simp [hij, hnot]
  · have hlt : j.1 + 1 ≤ i.1 := by have : ¬ (i.1 ≤ j.1) := hij; omega
    simp [hij, hlt]

/-- **Directed information chain rule at $k = 0$** (`\label{eq:prop_di_chain_mat}`,
`ISIT.tex:706`):
$I(X^m \to Y^m) = I_{\mathsf{inst}}(X^m, Y^m) + I(\mathsf{D}^1 \circ X^m \to Y^m)$. -/
theorem directedInfo_eq_instantaneousInfo_add_delayedDirectedInfo_one
    (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P) :
    directedInfo X Y P = instantaneousInfo X Y P + delayedDirectedInfo 1 X Y P := by
  rw [directedInfo_eq_sum_upperTri_infoMat X Y P hX hY,
    delayedDirectedInfo_eq_sum_shiftedUpperTri_infoMat 1 X Y P hX hY,
    instantaneousInfo_eq_trace_infoMat, Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [add_comm, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdiag : infoMat X Y P i i = ∑ j : Fin m, if i = j then infoMat X Y P i j else 0 := by simp
  rw [hdiag, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hij : i = j
  · subst hij; simp
  · have hiff : i ≤ j ↔ i.1 + 1 ≤ j.1 := by
      constructor
      · intro hle; have hne : i.1 ≠ j.1 := fun h ↦ hij (Fin.ext h); have : i.1 ≤ j.1 := hle; omega
      · intro hlt; change i.1 ≤ j.1; omega
    by_cases hlt : i.1 + 1 ≤ j.1
    · have hle : i ≤ j := hiff.mpr hlt; simp [hij, hlt, hle]
    · have hle : ¬ (i ≤ j) := fun h ↦ hlt (hiff.mp h); simp [hij, hlt, hle]

/-- **Amblard--Michel conservation law** (`\label{eq:conservation_amblard_infomat}`, eq. (7),
`ISIT.tex:198-202`):
$I(X^m; Y^m) = I(\mathsf{D}^1 \circ X^m \to Y^m) + I(\mathsf{D}^1 \circ Y^m \to X^m) +
I_{\mathsf{inst}}(X^m, Y^m)$. -/
theorem amblard_michel_conservation
    (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P) :
    mutualInfoRV (seqPrefix X m) (seqPrefix Y m) P =
      delayedDirectedInfo 1 X Y P + delayedDirectedInfo 1 Y X P + instantaneousInfo X Y P := by
  rw [massey_conservation X Y P hX hY,
    directedInfo_eq_instantaneousInfo_add_delayedDirectedInfo_one X Y P hX hY]
  abel

/-- Measurable equivalence identifying `seqWindow X 0 r` with `seqPrefix X r`. -/
private def equivWindowZeroPrefix (γ : Type*) [MeasurableSpace γ] (m r : ℕ) :
    (Fin (min r m - 0) → γ) ≃ᵐ (Fin (min r m) → γ) where
  toEquiv :=
    { toFun := fun v i ↦ v ⟨i.1, by omega⟩
      invFun := fun u i ↦ u ⟨i.1, by omega⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  measurable_toFun := Measurable.of_eval fun _ ↦ measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun _ ↦ measurable_pi_apply _

private lemma transferEntropy_zero_start_eq
    (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P)
    (t : Fin m) :
    transferEntropy X Y P t t.1 t.1 =
      condMutualInfoRV (seqPrefix X t.1) (Y t) (seqPrefix Y t.1) P := by
  rw [transferEntropy_def, Nat.sub_self]
  have h1 := condMutualInfoRV_comp_equiv
    (equivWindowZeroPrefix α m t.1) (MeasurableEquiv.refl β)
    (aemeasurable_seqWindow hX 0 t.1) (hY t) (aemeasurable_seqWindow hY 0 t.1)
  have h2 := condMutualInfoRV_comp_cond_equiv
    (equivWindowZeroPrefix β m t.1)
    (aemeasurable_seqPrefix hX t.1) (hY t) (aemeasurable_seqWindow hY 0 t.1)
  have heqX : equivWindowZeroPrefix α m t.1 ∘ seqWindow X 0 t.1 = seqPrefix X t.1 := by
    funext ω i; simp [equivWindowZeroPrefix]
  have heqY : equivWindowZeroPrefix β m t.1 ∘ seqWindow Y 0 t.1 = seqPrefix Y t.1 := by
    funext ω i; simp [equivWindowZeroPrefix]
  change condMutualInfoRV (equivWindowZeroPrefix α m t.1 ∘ seqWindow X 0 t.1) (Y t)
    (seqWindow Y 0 t.1) P = condMutualInfoRV (seqWindow X 0 t.1) (Y t) (seqWindow Y 0 t.1) P at h1
  rw [heqX] at h1; rw [heqY] at h2
  exact h1.symm.trans h2.symm

private lemma condMutualInfoRV_seqPrefix_congr_idx
    (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω) [IsFiniteMeasure P]
    {r₁ r₂ s₁ s₂ : ℕ} {j₁ j₂ : Fin m}
    (hr : r₁ = r₂) (hj : j₁ = j₂) (hs : s₁ = s₂) :
    condMutualInfoRV (seqPrefix X r₁) (Y j₁) (seqPrefix Y s₁) P =
      condMutualInfoRV (seqPrefix X r₂) (Y j₂) (seqPrefix Y s₂) P := by
  subst hr; subst hj; subst hs; rfl

/-- **Proposition 1 for $k = 1$** (`\label{prop:di_via_te}`, `ISIT.tex:220-247`):
$I(\mathsf{D}^1 \circ X^m \to Y^m) = \sum_{i=1}^{m-1} T^{X \to Y}_{i+1}(i, i)$. -/
theorem delayedDirectedInfo_one_eq_sum_transferEntropy
    (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P) :
    delayedDirectedInfo 1 X Y P =
      ∑ i ∈ Finset.range (m - 1),
        if hi : i + 1 < m then transferEntropy X Y P ⟨i + 1, hi⟩ (i + 1) (i + 1) else 0 := by
  rw [delayedDirectedInfo_def]
  cases m with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, condMutualInfoRV_seqPrefix_zero_left _ (hY _)
      (aemeasurable_seqPrefix hY 0), zero_add, Nat.add_sub_cancel]
    refine Finset.sum_bij (fun (i : Fin n) _ ↦ i.1)
      (fun i _ ↦ Finset.mem_range.mpr i.2)
      (fun i₁ _ i₂ _ h ↦ Fin.ext h)
      (fun i hi ↦ ⟨⟨i, Finset.mem_range.mp hi⟩, Finset.mem_univ _, rfl⟩)
      (fun i _ ↦ ?_)
    have hi : i.1 + 1 < n + 1 := Nat.succ_lt_succ i.2
    rw [dite_eq_left hi]
    have hte := transferEntropy_zero_start_eq X Y P hX hY i.succ
    dsimp only [Fin.val_succ] at hte
    change condMutualInfoRV (seqPrefix X (i.succ.1 + 1 - 1)) (Y i.succ)
      (seqPrefix Y i.succ.1) P = transferEntropy X Y P i.succ (i.1 + 1) (i.1 + 1)
    rw [hte]
    exact condMutualInfoRV_seqPrefix_congr_idx X Y P (by simp only [Fin.val_succ]; omega) rfl rfl

/-- **Corrected general decomposition of $k$-step delayed directed information**
(`\label{prop:di_via_te}`, `ISIT.tex:220-247`): for all $k \in \mathbb{N}$ (in particular
$1 \le k \le m$),
$I(\mathsf{D}^k \circ X^m \to Y^m) = \sum_{i=0}^{m-k-1} I(X^{i+1}; Y_{i+k} \mid Y^{i+k})$.
Unlike Schreiber's contiguous-window transfer entropy
$T^{X \to Y}_{i+k}(i+1, i+k) = I(X^{i+k}_{k-1}; Y_{i+k} \mid Y^{i+k})$, the $k$-step delayed
directed information conditions on the delayed initial prefix $X^{i+1}$. -/
theorem delayedDirectedInfo_eq_sum_shifted_cmi (k : ℕ)
    (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hY : ∀ j, AEMeasurable (Y j) P) :
    delayedDirectedInfo k X Y P =
      ∑ i ∈ Finset.range (m - k),
        if hi : i + k < m then
          condMutualInfoRV (seqPrefix X (i + 1)) (Y ⟨i + k, hi⟩) (seqPrefix Y (i + k)) P
        else 0 := by
  rw [delayedDirectedInfo_def]
  have hzero : ∀ j : Fin m, j.1 < k →
      condMutualInfoRV (seqPrefix X (j.1 + 1 - k)) (Y j) (seqPrefix Y j.1) P = 0 := by
    intro j hjk
    have hsub : j.1 + 1 - k = 0 := by omega
    rw [hsub]
    exact condMutualInfoRV_seqPrefix_zero_left X (hY j) (aemeasurable_seqPrefix hY j.1)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun j : Fin m ↦ k ≤ j.1))
    (fun j _ hj ↦ hzero j (Nat.not_le.mp (fun h ↦ hj (Finset.mem_filter.mpr
      ⟨Finset.mem_univ j, h⟩))))]
  refine Finset.sum_bij (fun (j : Fin m) _ ↦ j.1 - k)
    (fun j hj ↦ Finset.mem_range.mpr (by
      have := (Finset.mem_filter.mp hj).2; have := j.2; omega))
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      have h1 := (Finset.mem_filter.mp hj₁).2; have h2 := (Finset.mem_filter.mp hj₂).2
      ext; omega)
    (fun i hi ↦ ?_)
    (fun j hj ↦ ?_)
  · have him : i < m - k := Finset.mem_range.mp hi
    exact ⟨⟨i + k, by omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by dsimp; omega⟩
  · have hjk : k ≤ j.1 := (Finset.mem_filter.mp hj).2
    have hjlt : j.1 < m := j.2
    have hlt : j.1 - k + k < m := by omega
    rw [dite_eq_left hlt]
    exact condMutualInfoRV_seqPrefix_congr_idx X Y P
      (by omega) (by ext; dsimp; omega) (by omega)

/-- **Proposition 2 (Conservation of transfer entropy)** (`\label{prop:te_conservation}`,
`ISIT.tex:251-255`, `681-700`):
$I(X^m; Y^m) = \sum_{i=1}^{m-1} \bigl(T^{X \to Y}_{i+1}(i, i) + T^{Y \to X}_{i+1}(i, i)\bigr) +
I_{\mathsf{inst}}(X^m, Y^m)$. -/
theorem te_conservation
    (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P) :
    mutualInfoRV (seqPrefix X m) (seqPrefix Y m) P =
      (∑ i ∈ Finset.range (m - 1),
        if hi : i + 1 < m then
          transferEntropy X Y P ⟨i + 1, hi⟩ (i + 1) (i + 1) +
            transferEntropy Y X P ⟨i + 1, hi⟩ (i + 1) (i + 1)
        else 0) +
        instantaneousInfo X Y P := by
  rw [amblard_michel_conservation X Y P hX hY,
    delayedDirectedInfo_one_eq_sum_transferEntropy X Y P hX hY,
    delayedDirectedInfo_one_eq_sum_transferEntropy Y X P hY hX,
    ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : i + 1 < m <;> simp [hi]

/-- **Proposition 3 (Corrected directed information chain rule)** (`\label{prop:di_chain_rule}`,
`ISIT.tex:256-261`, `702-708`):
$I(\mathsf{D}^k \circ X^m \to Y^m) = I(\mathsf{D}^{k+1} \circ X^m \to Y^m) +
\sum_{i=k}^{m-1} \mathrm{I}^{X,Y}_{i-k, i}$. -/
theorem delayedDirectedInfo_chain_rule (k : ℕ)
    (X : Fin m → Ω → α) (Y : Fin m → Ω → β) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : ∀ i, AEMeasurable (X i) P) (hY : ∀ j, AEMeasurable (Y j) P) :
    delayedDirectedInfo k X Y P =
      delayedDirectedInfo (k + 1) X Y P +
        ∑ i : Fin m, if hk : k ≤ i.1 then infoMat X Y P ⟨i.1 - k, by omega⟩ i else 0 := by
  rw [delayedDirectedInfo_eq_sum_shiftedUpperTri_infoMat k X Y P hX hY,
    delayedDirectedInfo_eq_sum_shiftedUpperTri_infoMat (k + 1) X Y P hX hY]
  rw [Finset.sum_comm (f := fun r i ↦ if r.1 + k ≤ i.1 then infoMat X Y P r i else 0),
    Finset.sum_comm (f := fun r i ↦ if r.1 + (k + 1) ≤ i.1 then infoMat X Y P r i else 0),
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hk : k ≤ i.1
  · have hif : (if hk' : k ≤ i.1 then infoMat X Y P ⟨i.1 - k, by omega⟩ i else 0) =
        infoMat X Y P ⟨i.1 - k, by omega⟩ i := by split_ifs; rfl
    rw [hif]
    have hdiag : infoMat X Y P ⟨i.1 - k, by omega⟩ i =
        ∑ r : Fin m, if r = ⟨i.1 - k, by omega⟩ then infoMat X Y P r i else 0 := by simp
    rw [hdiag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    by_cases hr : r = ⟨i.1 - k, by omega⟩
    · subst hr
      have h1 : (i.1 - k) + k ≤ i.1 := by omega
      have h2 : ¬ ((i.1 - k) + (k + 1) ≤ i.1) := by omega
      simp [h1, h2]
    · have hrval : r.1 ≠ i.1 - k := fun h ↦ hr (Fin.ext h)
      have hiff : r.1 + k ≤ i.1 ↔ r.1 + (k + 1) ≤ i.1 := by omega
      by_cases hlt : r.1 + (k + 1) ≤ i.1
      · have hle : r.1 + k ≤ i.1 := hiff.mpr hlt; simp [hr, hlt, hle]
      · have hle : ¬ (r.1 + k ≤ i.1) := fun h ↦ hlt (hiff.mp h); simp [hr, hlt, hle]
  · have hif : (if hk' : k ≤ i.1 then infoMat X Y P ⟨i.1 - k, by omega⟩ i else 0) = 0 := by
      split_ifs; rfl
    rw [hif, add_zero]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have h1 : ¬ (r.1 + k ≤ i.1) := by omega
    have h2 : ¬ (r.1 + (k + 1) ≤ i.1) := by omega
    simp [h1, h2]

end PrefixAndMatrixDecompositions

section ErrataCounterexamples

private def boolSingletonEquiv (n : ℕ) (hn : n = 1) : (Fin n → Bool) ≃ᵐ Bool where
  toEquiv :=
    { toFun := fun v ↦ v ⟨0, by omega⟩
      invFun := fun b _ ↦ b
      left_inv := fun v ↦ funext fun i ↦ congrArg v (Fin.ext (by dsimp; omega))
      right_inv := fun _ ↦ rfl }
  measurable_toFun := measurable_pi_apply _
  measurable_invFun := Measurable.of_eval fun _ ↦ measurable_id

private lemma mutualInfoRV_id_uniformBool :
    mutualInfoRV (id : Bool → Bool) (id : Bool → Bool) uniformBoolMeasure =
      ENNReal.ofReal (Real.log 2) := by
  rw [mutualInfoRV_def]
  change mutualInfo (uniformBoolMeasure.map fun b ↦ (b, b)) = ENNReal.ofReal (Real.log 2)
  rw [← diagonalBoolMeasure_def, mutualInfo_diagonalBoolMeasure]

private lemma condMutualInfoRV_seqPrefix_one_id_uniformBool {m : ℕ} (hm : 1 ≤ m)
    {X : Fin m → Bool → Bool} (hX : ∀ i, AEMeasurable (X i) uniformBoolMeasure)
    (hX0 : X ⟨0, hm⟩ = id) {γ : Type*} [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (c : γ) :
    condMutualInfoRV (seqPrefix X 1) id (fun _ : Bool ↦ c) uniformBoolMeasure =
      ENNReal.ofReal (Real.log 2) := by
  rw [condMutualInfoRV_const_cond c (aemeasurable_seqPrefix hX 1) aemeasurable_id]
  have hmin : min 1 m = 1 := Nat.min_eq_left hm
  have hcomp := condMutualInfoRV_comp_equiv
    (boolSingletonEquiv (min 1 m) hmin) (MeasurableEquiv.refl Bool)
    (aemeasurable_seqPrefix hX 1) aemeasurable_id (aemeasurable_const (b := ()))
  have heqX : boolSingletonEquiv (min 1 m) hmin ∘ seqPrefix X 1 = (id : Bool → Bool) := by
    funext ω; simp [boolSingletonEquiv, hX0]
  change condMutualInfoRV (boolSingletonEquiv (min 1 m) hmin ∘ seqPrefix X 1) id
    (fun _ ↦ ()) uniformBoolMeasure =
    condMutualInfoRV (seqPrefix X 1) id (fun _ ↦ ()) uniformBoolMeasure at hcomp
  rw [heqX, condMutualInfoRV_const_cond () aemeasurable_id aemeasurable_id,
    condMutualInfoRV_const_cond () (aemeasurable_seqPrefix hX 1) aemeasurable_id] at hcomp
  rw [← hcomp, mutualInfoRV_id_uniformBool]

private lemma condMutualInfoRV_eq_zero_of_factor_cond
    {Ω α β γ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] [StandardBorelSpace α] [Nonempty α]
    [MeasurableSpace β] [StandardBorelSpace β] [Nonempty β]
    [MeasurableSpace γ]
    {X : Ω → α} {Y : Ω → β} {U : Ω → γ} {P : Measure Ω} [IsFiniteMeasure P]
    (hY : AEMeasurable Y P) (hU : AEMeasurable U P)
    {g : γ → α} (hg : Measurable g) (hX : X = fun ω ↦ g (U ω)) :
    condMutualInfoRV X Y U P = 0 := by
  rw [hX]
  refine nonpos_iff_eq_zero.mp ?_
  have hle := condMutualInfoRV_comp_left_le
    (aemeasurable_const (b := ())) hY hU (f := fun p : Unit × γ ↦ g p.2)
    (hg.comp measurable_snd)
  rwa [condMutualInfoRV_const_left () hY hU] at hle

/-- **Counterexample to Proposition 1 (`\label{prop:di_via_te}`, `ISIT.tex:223`)** for
$m = 3, k = 2$ on `Bool`-valued sequences under `uniformBoolMeasure`:
$I(\mathsf{D}^2 \circ X^3 \to Y^3) = \log 2 \ne 0 = \sum_{i=1}^{3-2} T^{X \to Y}_{i+1}(i, i)$. -/
theorem counterexample_prop_di_via_te :
    ∃ (X Y : Fin 3 → Bool → Bool),
      (∀ i, Measurable (X i)) ∧ (∀ j, Measurable (Y j)) ∧
      delayedDirectedInfo 2 X Y uniformBoolMeasure ≠
        ∑ i ∈ Finset.range (3 - 2),
          if hi : i + 1 < 3 then
            transferEntropy X Y uniformBoolMeasure ⟨i + 1, hi⟩ (i + 1) (i + 1)
          else 0 := by
  let X : Fin 3 → Bool → Bool := ![id, fun _ ↦ false, fun _ ↦ false]
  let Y : Fin 3 → Bool → Bool := ![fun _ ↦ false, fun _ ↦ false, id]
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> dsimp [X] <;> fun_prop
  · intro j; fin_cases j <;> dsimp [Y] <;> fun_prop
  · have hX : ∀ i, AEMeasurable (X i) uniformBoolMeasure := fun i ↦ by
      fin_cases i <;> dsimp [X] <;> fun_prop
    have hY : ∀ j, AEMeasurable (Y j) uniformBoolMeasure := fun j ↦ by
      fin_cases j <;> dsimp [Y] <;> fun_prop
    have hlhs : delayedDirectedInfo 2 X Y uniformBoolMeasure = ENNReal.ofReal (Real.log 2) := by
      rw [delayedDirectedInfo_def, Fin.sum_univ_three]
      simp only [Fin.val_zero, Fin.val_one, Fin.val_two]
      rw [condMutualInfoRV_seqPrefix_zero_left X (hY 0) (aemeasurable_seqPrefix hY 0),
        condMutualInfoRV_seqPrefix_zero_left X (hY 1) (aemeasurable_seqPrefix hY 1),
        zero_add, zero_add]
      have hY2const : seqPrefix Y 2 = fun _ ↦ (fun _ : Fin (min 2 3) ↦ false) := by
        funext ω i; fin_cases i <;> simp [Y]
      have hY2id : Y 2 = id := rfl
      rw [hY2const, hY2id]
      exact condMutualInfoRV_seqPrefix_one_id_uniformBool (by decide) hX rfl _
    have hrhs : ∑ i ∈ Finset.range (3 - 2),
        (if hi : i + 1 < 3 then
          transferEntropy X Y uniformBoolMeasure ⟨i + 1, hi⟩ (i + 1) (i + 1)
        else 0) = 0 := by
      rw [show 3 - 2 = 1 from rfl, Finset.sum_range_one]
      have hlt : 0 + 1 < 3 := by omega
      rw [dite_eq_left hlt, transferEntropy_def]
      have hY1const : Y ⟨0 + 1, hlt⟩ = fun _ ↦ false := rfl
      rw [hY1const]
      exact condMutualInfoRV_const_right false
        (aemeasurable_seqWindow hX _ _) (aemeasurable_seqWindow hY _ _)
    rw [hlhs, hrhs]
    exact ne_of_gt (ENNReal.ofReal_pos.mpr (Real.log_pos one_lt_two))

/-- **Counterexample to Proposition 3 (`\label{prop:di_chain_rule}`, `ISIT.tex:259`)** for
$m = 2, k = 0$ on `Bool`-valued sequences under `uniformBoolMeasure`:
$I(\mathsf{D}^0 \circ X^2 \to Y^2) = \log 2 \ne \log 2 + \log 2 =
I(\mathsf{D}^1 \circ X^2 \to Y^2) + \sum_{i=1}^2 I(X_i; Y_i \mid Y^{i-1})$. -/
theorem counterexample_prop_di_chain_rule :
    ∃ (X Y : Fin 2 → Bool → Bool),
      (∀ i, Measurable (X i)) ∧ (∀ j, Measurable (Y j)) ∧
      delayedDirectedInfo 0 X Y uniformBoolMeasure ≠
        delayedDirectedInfo 1 X Y uniformBoolMeasure +
          ∑ i : Fin 2,
            condMutualInfoRV
              (fun ω ↦ if hk : 0 ≤ i.1 then X ⟨i.1 - 0, by omega⟩ ω else false)
              (Y i) (seqPrefix Y i.1) uniformBoolMeasure := by
  let X : Fin 2 → Bool → Bool := ![id, id]
  let Y : Fin 2 → Bool → Bool := ![fun _ ↦ false, id]
  refine ⟨X, Y, ?_, ?_, ?_⟩
  · intro i; fin_cases i <;> dsimp [X] <;> fun_prop
  · intro j; fin_cases j <;> dsimp [Y] <;> fun_prop
  · have hX : ∀ i, AEMeasurable (X i) uniformBoolMeasure := fun i ↦ by
      fin_cases i <;> dsimp [X] <;> fun_prop
    have hY : ∀ j, AEMeasurable (Y j) uniformBoolMeasure := fun j ↦ by
      fin_cases j <;> dsimp [Y] <;> fun_prop
    have hY1const : seqPrefix Y 1 = fun _ ↦ (fun _ : Fin (min 1 2) ↦ false) := by
      funext ω i; fin_cases i; simp [Y]
    have hdd1 : delayedDirectedInfo 1 X Y uniformBoolMeasure = ENNReal.ofReal (Real.log 2) := by
      rw [delayedDirectedInfo_def, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one]
      rw [condMutualInfoRV_seqPrefix_zero_left X (hY 0) (aemeasurable_seqPrefix hY 0), zero_add]
      have hY1id : Y 1 = id := rfl
      rw [hY1const, hY1id]
      exact condMutualInfoRV_seqPrefix_one_id_uniformBool (by decide) hX rfl _
    have hinst : instantaneousInfo X Y uniformBoolMeasure = 0 := by
      rw [instantaneousInfo_def, Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one]
      have h0 : condMutualInfoRV (X 0) (Y 0)
          (fun ω ↦ (seqPrefix X 0 ω, seqPrefix Y 0 ω)) uniformBoolMeasure = 0 := by
        have hY0 : Y 0 = fun _ ↦ false := rfl
        rw [hY0]
        exact condMutualInfoRV_const_right false (hX 0)
          ((aemeasurable_seqPrefix hX 0).prodMk (aemeasurable_seqPrefix hY 0))
      have h1 : condMutualInfoRV (X 1) (Y 1)
          (fun ω ↦ (seqPrefix X 1 ω, seqPrefix Y 1 ω)) uniformBoolMeasure = 0 :=
        condMutualInfoRV_eq_zero_of_factor_cond (hY 1)
          ((aemeasurable_seqPrefix hX 1).prodMk (aemeasurable_seqPrefix hY 1))
          (g := fun p ↦ p.1 ⟨0, by decide⟩)
          ((measurable_pi_apply _).comp measurable_fst)
          (by funext ω; simp [X])
      rw [h0, h1, add_zero]
    have hlhs : delayedDirectedInfo 0 X Y uniformBoolMeasure = ENNReal.ofReal (Real.log 2) := by
      rw [delayedDirectedInfo_zero,
        directedInfo_eq_instantaneousInfo_add_delayedDirectedInfo_one X Y uniformBoolMeasure hX hY,
        hinst, hdd1, zero_add]
    have hsum : ∑ i : Fin 2,
        condMutualInfoRV
          (fun ω ↦ if hk : 0 ≤ i.1 then X ⟨i.1 - 0, by omega⟩ ω else false)
          (Y i) (seqPrefix Y i.1) uniformBoolMeasure = ENNReal.ofReal (Real.log 2) := by
      rw [Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one]
      have h0 : condMutualInfoRV
          (fun ω ↦ if hk : 0 ≤ (0 : ℕ) then X ⟨0 - 0, by omega⟩ ω else false)
          (Y 0) (seqPrefix Y 0) uniformBoolMeasure = 0 := by
        have hY0 : Y 0 = fun _ ↦ false := rfl
        rw [hY0]
        exact condMutualInfoRV_const_right false
          (by dsimp; exact hX 0) (aemeasurable_seqPrefix hY 0)
      have h1 : condMutualInfoRV
          (fun ω ↦ if hk : 0 ≤ (1 : ℕ) then X ⟨1 - 0, by omega⟩ ω else false)
          (Y 1) (seqPrefix Y 1) uniformBoolMeasure =
          ENNReal.ofReal (Real.log 2) := by
        have harg : (fun ω ↦
            if hk : 0 ≤ (1 : ℕ) then X ⟨1 - 0, by omega⟩ ω else false) =
            (id : Bool → Bool) := by
          funext ω; simp [X]
        have hY1 : Y 1 = id := rfl
        rw [harg, hY1, hY1const,
          condMutualInfoRV_const_cond _ aemeasurable_id aemeasurable_id,
          mutualInfoRV_id_uniformBool]
      rw [h0, h1, zero_add]
    rw [hlhs, hdd1, hsum]
    intro hcontra
    have hreal := congrArg ENNReal.toReal hcontra
    rw [ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (Real.log_nonneg one_le_two)] at hreal
    linarith [Real.log_pos one_lt_two]

end ErrataCounterexamples

end Papers.arxiv_2405_16463
