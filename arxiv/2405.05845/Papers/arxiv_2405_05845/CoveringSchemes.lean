module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinayak Ramkumar, Netanel Raviv, Itzhak
   Tamo, "Non-Binary Covering Codes for Low-Access Computations", arXiv:2405.05845 (v1),
   https://arxiv.org/abs/2405.05845v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2405_05845.Defs

import Mathlib.Topology.Algebra.Order.Field

/-!
# General and $\mathbb{F}_p$ Covering-Code Low-Access Protocols

This module formalizes Section III-A of Vinayak Ramkumar, Netanel Raviv, and Itzhak Tamo,
*"Non-Binary Covering Codes for Low-Access Computations"*, `arXiv:2405.05845v1`:

1. **General covering-code scheme (Theorem 1)**:
   `protocolOfCoveringCode`, `isFeasiblePair_of_coveringRadius_le`,
   `isFeasiblePair_of_coveringCode`.
2. **Balanced $\mathbb{R}$-representation (Equation (1))**:
   `coeffSetFp`, `coeffSetFp_three`, `ncard_coeffSetFp`, `fpToReal`, `fpToReal_injective`,
   `surjOn_fpToReal`, `fpToReal_neg`.
3. **Weight- and sign-reduced subcode (Definition 1)**:
   `lowWeightSubcode`, `IsReducedCode`, `reducedCode`, `isReducedCode_reducedCode`,
   `natCard_eq_of_isReducedCode`, `two_mul_natCard_reducedCode_of_neg_mem`.
4. **Reduced $\mathbb{F}_p$ and $\mathbb{F}_3$ schemes (Theorem 2 & Corollary 1)**:
   `protocolOfFpCoveringCode`, `isFeasiblePair_coeffSetFp_of_isReducedCode`,
   `isFeasiblePair_coeffSetFp_of_coveringCode`, `isFeasiblePair_ternary_of_coveringCode`, and
   the Corollary 1 denominator counterexample `not_isFeasiblePair_ternary_univ_div_three`.

## Main declarations
* `Papers.arxiv_2405_05845.protocolOfCoveringCode`,
  `Papers.arxiv_2405_05845.isFeasiblePair_of_coveringRadius_le`,
  `Papers.arxiv_2405_05845.isFeasiblePair_of_coveringCode`
* `Papers.arxiv_2405_05845.coeffSetFp`, `Papers.arxiv_2405_05845.coeffSetFp_three`,
  `Papers.arxiv_2405_05845.ncard_coeffSetFp`, `Papers.arxiv_2405_05845.fpToReal`,
  `Papers.arxiv_2405_05845.fpToReal_neg`, `Papers.arxiv_2405_05845.surjOn_fpToReal`
* `Papers.arxiv_2405_05845.lowWeightSubcode`, `Papers.arxiv_2405_05845.IsReducedCode`,
  `Papers.arxiv_2405_05845.reducedCode`, `Papers.arxiv_2405_05845.isReducedCode_reducedCode`,
  `Papers.arxiv_2405_05845.natCard_eq_of_isReducedCode`,
  `Papers.arxiv_2405_05845.two_mul_natCard_reducedCode_of_neg_mem`
* `Papers.arxiv_2405_05845.protocolOfFpCoveringCode`,
  `Papers.arxiv_2405_05845.isFeasiblePair_coeffSetFp_of_isReducedCode`,
  `Papers.arxiv_2405_05845.isFeasiblePair_coeffSetFp_of_coveringCode`,
  `Papers.arxiv_2405_05845.isFeasiblePair_ternary_of_coveringCode`,
  `Papers.arxiv_2405_05845.not_isFeasiblePair_ternary_univ_div_three`

## Source correspondence
* `arXiv.tex` (`arXiv:2405.05845v1`):
  * Theorem 1 (`\label{thm:general}`, lines 470–486): `protocolOfCoveringCode`,
    `isFeasiblePair_of_coveringRadius_le`, `isFeasiblePair_of_coveringCode`.
  * Equation (1) (`\label{eq:R_representation}`, lines 487–501): `coeffSetFp`, `fpToReal`.
  * Definition 1 (`\label{def:hatC}`, lines 503–507): `lowWeightSubcode`, `IsReducedCode`,
    `reducedCode`.
  * Theorem 2 (`\label{theorem:Fp}`, lines 527–559): `protocolOfFpCoveringCode`,
    `isFeasiblePair_coeffSetFp_of_isReducedCode`, `isFeasiblePair_coeffSetFp_of_coveringCode`.
  * Corollary 1 (`\label{cor:F3}`, lines 562–565): `isFeasiblePair_ternary_of_coveringCode`,
    `not_isFeasiblePair_ternary_univ_div_three`.

## Formalization Notes
* Corollary 1 (`\label{cor:F3}`, `arXiv.tex` lines 562–565) prints `\frac{m+|\tilde{C}|}{p}`
  with denominator $p = 3$ instead of block length $m$. `not_isFeasiblePair_ternary_univ_div_three`
  disproves the literal denominator-$p$ formula at $m = 1$, $C = \mathbb{F}_3^1$, while
  `isFeasiblePair_ternary_of_coveringCode` proves the repaired denominator-$m$ statement.
-/

public section

open Filter Finset Function Matrix Set Topology

namespace Papers.arxiv_2405_05845

/-! ### Section III-A: General Covering-Code Scheme (Theorem 1) -/

section GeneralCoveringScheme

/-- The systematic augmented matrix $M = [I_m \mid B] \in \mathbb{R}^{m \times (m + N)}$ whose
first $m$ columns form the $m \times m$ identity matrix and whose remaining $N$ columns are given by
$B_0, \dots, B_{N - 1} \in \mathbb{R}^m$. -/
private def systematicAugmentedMatrix {m N : ℕ} (B : Fin N → Fin m → ℝ) :
    Matrix (Fin m) (Fin (m + N)) ℝ :=
  fun i j ↦
    if h : j.1 < m then (if i.1 = j.1 then 1 else 0)
    else B ⟨j.1 - m, by omega⟩ i

private lemma vecMul_systematicAugmentedMatrix_castAdd {m N : ℕ} (B : Fin N → Fin m → ℝ)
    (x : Fin m → ℝ) (i : Fin m) :
    (x ᵥ* systematicAugmentedMatrix B) (Fin.castAdd N i) = x i := by
  simp only [vecMul, dotProduct, systematicAugmentedMatrix, Fin.val_castAdd, i.isLt, ↓reduceDIte]
  rw [Finset.sum_eq_single i]
  · simp
  · intro r _ hr
    have hval : r.1 ≠ i.1 := Fin.val_ne_of_ne hr
    simp [hval]
  · intro hi
    exact False.elim (hi (Finset.mem_univ i))

private lemma vecMul_systematicAugmentedMatrix_natAdd {m N : ℕ} (B : Fin N → Fin m → ℝ)
    (x : Fin m → ℝ) (idx : Fin N) :
    (x ᵥ* systematicAugmentedMatrix B) (Fin.natAdd m idx) = B idx ⬝ᵥ x := by
  simp only [vecMul, dotProduct, systematicAugmentedMatrix, Fin.val_natAdd]
  have hlt : ¬ (m + idx.1 < m) := by omega
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [hlt, mul_comm]

private lemma isSystematicMatrix_systematicAugmentedMatrix {m N : ℕ} (B : Fin N → Fin m → ℝ) :
    IsSystematicMatrix (systematicAugmentedMatrix B) :=
  isSystematicMatrix_iff.mpr fun i ↦
    ⟨Fin.castAdd N i, fun x ↦ vecMul_systematicAugmentedMatrix_castAdd B x i⟩

private lemma canRecoverWithinAccess_systematicAugmentedMatrix_of_card_support_le
    {m N ℓ : ℕ} (B : Fin N → Fin m → ℝ) (w : Fin m → ℝ)
    (hw : (Finset.univ.filter fun i : Fin m ↦ w i ≠ 0).card ≤ ℓ) :
    CanRecoverWithinAccess (systematicAugmentedMatrix B) ℓ w := by
  classical
  let Δ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ w i ≠ 0
  let S : Finset (Fin (m + N)) := Δ.map (Fin.castAddEmb N)
  rw [canRecoverWithinAccess_iff]
  refine ⟨S, by simpa [S, Δ] using hw,
    fun j ↦ if h : j.1 < m then w ⟨j.1, h⟩ else 0, fun x ↦ ?_⟩
  rw [Finset.sum_map]
  simp only [Fin.castAddEmb_apply, Fin.val_castAdd, Fin.is_lt, ↓reduceDIte, Fin.eta,
    vecMul_systematicAugmentedMatrix_castAdd]
  simp only [dotProduct]
  rw [← Finset.sum_subset (Finset.subset_univ Δ)]
  intro i _ hi
  simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
  simp [hi]

private lemma canRecoverWithinAccess_systematicAugmentedMatrix_of_signed_col
    {m N r : ℕ} (B : Fin N → Fin m → ℝ) (w : Fin m → ℝ) (idx : Fin N) (s : ℝ)
    (hdiff : (Finset.univ.filter fun i : Fin m ↦ w i ≠ s * B idx i).card ≤ r) :
    CanRecoverWithinAccess (systematicAugmentedMatrix B) (r + 1) w := by
  classical
  let Δ : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ w i ≠ s * B idx i
  let colNode : Fin (m + N) := Fin.natAdd m idx
  let S : Finset (Fin (m + N)) := insert colNode (Δ.map (Fin.castAddEmb N))
  have hnotMem : colNode ∉ Δ.map (Fin.castAddEmb N) := by
    intro hmem
    rcases Finset.mem_map.mp hmem with ⟨i, -, heq⟩
    have hval : (Fin.castAddEmb N i).1 = colNode.1 := congrArg Fin.val heq
    simp only [Fin.castAddEmb_apply, Fin.val_castAdd, colNode, Fin.val_natAdd] at hval
    omega
  have hcard : S.card ≤ r + 1 := by
    rw [Finset.card_insert_of_notMem hnotMem, Finset.card_map]
    exact Nat.add_le_add_right hdiff 1
  let c : Fin (m + N) → ℝ := fun j ↦
    if h : j.1 < m then w ⟨j.1, h⟩ - s * B idx ⟨j.1, h⟩
    else if j = colNode then s else 0
  rw [canRecoverWithinAccess_iff]
  refine ⟨S, hcard, c, fun x ↦ ?_⟩
  rw [Finset.sum_insert hnotMem, Finset.sum_map]
  have hc_col : c colNode = s := by
    have hlt : ¬ (colNode.1 < m) := by simp [colNode]
    simp [c, hlt]
  have hc_sys : ∀ i : Fin m, c (Fin.castAdd N i) = w i - s * B idx i := fun i ↦ by
    simp [c, i.isLt]
  rw [hc_col, vecMul_systematicAugmentedMatrix_natAdd]
  simp only [Fin.castAddEmb_apply, hc_sys, vecMul_systematicAugmentedMatrix_castAdd]
  have hdiff_sum : (∑ i ∈ Δ, (w i - s * B idx i) * x i) =
      ∑ i : Fin m, (w i - s * B idx i) * x i := by
    refine Finset.sum_subset (Finset.subset_univ Δ) fun i _ hi ↦ ?_
    simp only [Δ, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
    simp [hi]
  rw [hdiff_sum]
  simp only [dotProduct, Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Given a nonempty code $C \subseteq \alpha^m$ of covering radius at most $r$ and a finite
coefficient set $A \subseteq \mathbb{R}$ with $|A| = |\alpha|$, the covering-code protocol of
parameters $(m, m + |C|, r + 1)$ encodes $x \in \mathbb{R}^m$ via $M = [I_m \mid B]$, where the
columns of $B$ are all codewords of $C$ mapped into $A^m$. -/
noncomputable def protocolOfCoveringCode {α : Type*} [Fintype α] [DecidableEq α]
    {m r : ℕ} {C : Set (Fin m → α)} (hC : C.Nonempty) (hr : TauCeti.coveringRadius C ≤ r)
    {A : Set ℝ} (hA_fin : A.Finite) (hA_card : A.ncard = Fintype.card α) :
    Protocol A m (m + Nat.card C) (r + 1) := by
  classical
  have : Finite A := hA_fin
  have hcard_eq : Nat.card α = Nat.card A := by
    rw [Nat.card_eq_fintype_card, Nat.card_coe_set_eq, hA_card]
  let eA : α ≃ A := (Finite.equivFinOfCardEq hcard_eq).trans (Finite.equivFin A).symm
  let eC : Fin (Nat.card C) ≃ C := (Finite.equivFin C).symm
  let B : Fin (Nat.card C) → Fin m → ℝ := fun idx i ↦ (eA ((eC idx).1 i)).1
  refine
    { encodingMatrix := systematicAugmentedMatrix B
      isSystematic := isSystematicMatrix_systematicAugmentedMatrix B
      recover := fun w hw ↦ ?_ }
  let w_sigma : Fin m → α := fun i ↦ eA.symm ⟨w i, hw i⟩
  obtain ⟨c, hcC, hball⟩ := (TauCeti.coveringRadius_le_iff hC).mp hr w_sigma
  rw [TauCeti.mem_hammingBall, hammingDist_comm] at hball
  let idx : Fin (Nat.card C) := eC.symm ⟨c, hcC⟩
  refine canRecoverWithinAccess_systematicAugmentedMatrix_of_signed_col B w idx 1 ?_
  have hfilter : (Finset.univ.filter fun i : Fin m ↦ w i ≠ 1 * B idx i) =
      Finset.univ.filter fun i : Fin m ↦ w_sigma i ≠ c i := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, one_mul, B, idx,
      Equiv.apply_symm_apply, ne_eq]
    constructor
    · intro hne heq
      apply hne
      have h1 : eA (w_sigma i) = ⟨w i, hw i⟩ := eA.apply_symm_apply ⟨w i, hw i⟩
      rw [← heq, h1]
    · intro hne heq
      apply hne
      apply eA.injective
      ext
      have h1 : (eA (w_sigma i)).1 = w i :=
        congrArg Subtype.val (eA.apply_symm_apply ⟨w i, hw i⟩)
      exact h1.trans heq
  rw [hfilter]
  exact hball

/-- If a nonempty code $C \subseteq \alpha^m$ ($m > 0$) has covering radius at most $r$ and
$A \subseteq \mathbb{R}$ is a finite set of cardinality $|\alpha|$, then
$((m + |C|) / m, (r + 1) / m)$ is $A$-feasible. -/
theorem isFeasiblePair_of_coveringRadius_le {α : Type*} [Fintype α] [DecidableEq α]
    {m r : ℕ} (hm : 0 < m) {C : Set (Fin m → α)} (hC : C.Nonempty)
    (hr : TauCeti.coveringRadius C ≤ r)
    {A : Set ℝ} (hA_fin : A.Finite) (hA_card : A.ncard = Fintype.card α) :
    IsFeasiblePair A (((m : ℝ) + (Nat.card C : ℝ)) / (m : ℝ))
      (((r : ℝ) + 1) / (m : ℝ)) := by
  simpa [Nat.cast_add] using
    isFeasiblePair_of_protocol hm (protocolOfCoveringCode hC hr hA_fin hA_card)

/-- **Theorem 1**: if a nonempty code $C \subseteq \alpha^m$ ($m > 0$) over
a finite alphabet $\alpha$ has covering radius $r$, then $((m + |C|) / m, (r + 1) / m)$ is
$A$-feasible for every finite set $A \subseteq \mathbb{R}$ of cardinality $|\alpha|$. -/
theorem isFeasiblePair_of_coveringCode {α : Type*} [Fintype α] [DecidableEq α]
    {m : ℕ} (hm : 0 < m) {C : Set (Fin m → α)} (hC : C.Nonempty)
    {A : Set ℝ} (hA_fin : A.Finite) (hA_card : A.ncard = Fintype.card α) :
    IsFeasiblePair A (((m : ℝ) + (Nat.card C : ℝ)) / (m : ℝ))
      (((TauCeti.coveringRadius C : ℝ) + 1) / (m : ℝ)) :=
  isFeasiblePair_of_coveringRadius_le hm hC le_rfl hA_fin hA_card

end GeneralCoveringScheme

/-! ### Section III-A: Coefficient Set $\mathcal{A}_p$, Representation (1), Def 1 & Thm 2 -/

section FpCoveringScheme

/-- The balanced integer coefficient set
$\mathcal{A}_p = \{0, \pm 1, \dots, \pm \lfloor (p - 1)/2 \rfloor\} \subseteq \mathbb{R}$. -/
def coeffSetFp (p : ℕ) : Set ℝ :=
  {x : ℝ | ∃ k : ℤ, |k| ≤ ((p - 1 : ℕ) : ℤ) / 2 ∧ x = (k : ℝ)}

/-- Definitional expansion of `coeffSetFp`. -/
theorem coeffSetFp_def (p : ℕ) :
    coeffSetFp p = {x : ℝ | ∃ k : ℤ, |k| ≤ ((p - 1 : ℕ) : ℤ) / 2 ∧ x = (k : ℝ)} := by rfl

@[simp, grind =]
theorem mem_coeffSetFp {p : ℕ} {x : ℝ} :
    x ∈ coeffSetFp p ↔ ∃ k : ℤ, |k| ≤ ((p - 1 : ℕ) : ℤ) / 2 ∧ x = (k : ℝ) := by rfl

private lemma coeffSetFp_eq_coe_image_Icc (p : ℕ) :
    coeffSetFp p =
      (((Finset.Icc (-(((p - 1 : ℕ) : ℤ) / 2)) (((p - 1 : ℕ) : ℤ) / 2)).image
        (Int.cast : ℤ → ℝ) : Finset ℝ) : Set ℝ) := by
  ext x
  simp only [mem_coeffSetFp, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc,
    ← abs_le]
  tauto

/-- For every $p \in \mathbb{N}$, the coefficient set $\mathcal{A}_p$ is finite. -/
theorem finite_coeffSetFp (p : ℕ) : (coeffSetFp p).Finite := by
  rw [coeffSetFp_eq_coe_image_Icc]
  exact Finset.finite_toSet _

/-- For $p = 3$, the balanced coefficient set is $\mathcal{A}_3 = \{0, 1, -1\}$. -/
theorem coeffSetFp_three : coeffSetFp 3 = {0, 1, -1} := by
  ext x
  simp only [mem_coeffSetFp, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [abs_le] at hk
    have hk' : k = 0 ∨ k = 1 ∨ k = -1 := by omega
    rcases hk' with rfl | rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide, by norm_num⟩
    · exact ⟨1, by decide, by norm_num⟩
    · exact ⟨-1, by decide, by norm_num⟩

/-- For any odd natural number $p$, the balanced coefficient set $\mathcal{A}_p$ has exact
cardinality $p$. -/
theorem ncard_coeffSetFp {p : ℕ} (hp : Odd p) : (coeffSetFp p).ncard = p := by
  rw [coeffSetFp_eq_coe_image_Icc, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ Int.cast_injective, Int.card_Icc]
  rcases hp with ⟨m, rfl⟩
  omega

/-- For any prime $p > 2$, the balanced coefficient set $\mathcal{A}_p$ has exact cardinality
$p$. -/
theorem ncard_coeffSetFp_of_prime {p : ℕ} (hp : Nat.Prime p) (hp2 : 2 < p) :
    (coeffSetFp p).ncard = p :=
  ncard_coeffSetFp (hp.odd_of_ne_two (by omega))

/-- The balanced $\mathbb{R}$-representation (Eq. 1) of $\mathbb{F}_p = \mathrm{ZMod}\ p$ mapping
$\bar{0}, \dots, \overline{(p - 1)/2}$ to $0, \dots, (p - 1)/2$ and
$\overline{(p + 1)/2}, \dots, \overline{p - 1}$ to $-(p - 1)/2, \dots, -1$. -/
def fpToReal {p : ℕ} (x : ZMod p) : ℝ :=
  if x.val ≤ (p - 1) / 2 then (x.val : ℝ) else (x.val : ℝ) - (p : ℝ)

/-- Definitional expansion of `fpToReal`. -/
theorem fpToReal_def {p : ℕ} (x : ZMod p) :
    fpToReal x = if x.val ≤ (p - 1) / 2 then (x.val : ℝ) else (x.val : ℝ) - (p : ℝ) := by rfl

private def fpToInt {p : ℕ} (x : ZMod p) : ℤ :=
  if x.val ≤ (p - 1) / 2 then (x.val : ℤ) else (x.val : ℤ) - (p : ℤ)

private lemma fpToReal_eq_intCast {p : ℕ} (x : ZMod p) : fpToReal x = (fpToInt x : ℝ) := by
  unfold fpToReal fpToInt
  split_ifs <;> push_cast <;> rfl

private lemma intCast_fpToInt {p : ℕ} [NeZero p] (x : ZMod p) : (fpToInt x : ZMod p) = x := by
  unfold fpToInt
  split_ifs <;> simp

@[simp, grind =]
theorem fpToReal_zero (p : ℕ) : fpToReal (0 : ZMod p) = 0 := by
  simp [fpToReal]

/-- On $\mathbb{F}_3$, `fpToReal` maps $\bar{0} \mapsto 0$. -/
theorem fpToReal_three_zero : fpToReal (0 : ZMod 3) = 0 := by simp

/-- On $\mathbb{F}_3$, `fpToReal` maps $\bar{1} \mapsto 1$. -/
theorem fpToReal_three_one : fpToReal (1 : ZMod 3) = 1 := by
  rw [fpToReal_def]
  have hval : (1 : ZMod 3).val = 1 := rfl
  rw [hval]
  norm_num

/-- On $\mathbb{F}_3$, `fpToReal` maps $\bar{2} \mapsto -1$. -/
theorem fpToReal_three_two : fpToReal (2 : ZMod 3) = -1 := by
  rw [fpToReal_def]
  have hval : (2 : ZMod 3).val = 2 := rfl
  rw [hval]
  norm_num

/-- The balanced $\mathbb{R}$-representation `fpToReal` is injective for every $p > 0$. -/
theorem fpToReal_injective {p : ℕ} [NeZero p] : Function.Injective (fpToReal (p := p)) := by
  intro x y hxy
  rw [fpToReal_eq_intCast, fpToReal_eq_intCast] at hxy
  have hint : fpToInt x = fpToInt y := Int.cast_injective hxy
  rw [← intCast_fpToInt x, ← intCast_fpToInt y, hint]

/-- Under `fpToReal`, an element of $\mathrm{ZMod}\ p$ maps to $0 \in \mathbb{R}$ if and only if
it is $\bar{0}$. -/
@[simp, grind =]
theorem fpToReal_eq_zero_iff {p : ℕ} [NeZero p] (x : ZMod p) :
    fpToReal x = 0 ↔ x = 0 := by
  rw [← fpToReal_zero p, fpToReal_injective.eq_iff]

/-- For odd $p$, every element of $\mathrm{ZMod}\ p$ maps into $\mathcal{A}_p$ under `fpToReal`. -/
theorem fpToReal_mem_coeffSetFp {p : ℕ} (hp : Odd p) (x : ZMod p) :
    fpToReal x ∈ coeffSetFp p := by
  have hp_pos : 0 < p := Odd.pos hp
  have : NeZero p := ⟨by omega⟩
  have hlt : x.val < p := ZMod.val_lt x
  rw [mem_coeffSetFp]
  refine ⟨fpToInt x, ?_, fpToReal_eq_intCast x⟩
  unfold fpToInt
  rcases hp with ⟨m, rfl⟩
  rw [abs_le]
  split_ifs with hle <;> omega

/-- For odd $p$, the range of `fpToReal` on $\mathrm{ZMod}\ p$ is exactly $\mathcal{A}_p$. -/
theorem surjOn_fpToReal {p : ℕ} (hp : Odd p) :
    Set.range (fpToReal (p := p)) = coeffSetFp p := by
  have hp_pos : 0 < p := Odd.pos hp
  have : NeZero p := ⟨by omega⟩
  refine Set.eq_of_subset_of_ncard_le (Set.range_subset_iff.mpr (fpToReal_mem_coeffSetFp hp)) ?_
    (finite_coeffSetFp p)
  rw [ncard_coeffSetFp hp, Set.ncard_range_of_injective fpToReal_injective, Nat.card_zmod]

/-- For odd $p$, `fpToReal` is homomorphic with respect to negation:
$\mathrm{fpToReal}(-x) = -\mathrm{fpToReal}(x)$. -/
theorem fpToReal_neg {p : ℕ} (hp : Odd p) (x : ZMod p) :
    fpToReal (-x) = -fpToReal x := by
  have hp_pos : 0 < p := Odd.pos hp
  have : NeZero p := ⟨by omega⟩
  by_cases hx : x = 0
  · subst hx; simp
  · have hval_pos : 0 < x.val := Nat.pos_of_ne_zero fun h ↦ hx ((ZMod.val_eq_zero x).mp h)
    have hval_lt : x.val < p := ZMod.val_lt x
    have hneg_val : (-x).val = p - x.val := by simp [ZMod.neg_val, hx]
    unfold fpToReal
    rw [hneg_val]
    rcases hp with ⟨m, rfl⟩
    split_ifs with h1 h2
    · omega
    · rw [Nat.cast_sub (by omega)]; ring
    · rw [Nat.cast_sub (by omega)]; ring
    · omega

/-- The low-weight subcode $\mathcal{S} = \{c \in \mathcal{C} \mid w_{\mathrm{H}}(c) \le 1\}$
consisting of all codewords of $C$ of Hamming weight at most $1$ (Definition 1). -/
def lowWeightSubcode {p m : ℕ} (C : Set (Fin m → ZMod p)) : Set (Fin m → ZMod p) :=
  {c ∈ C | hammingNorm c ≤ 1}

/-- Definitional expansion of `lowWeightSubcode`. -/
theorem lowWeightSubcode_def {p m : ℕ} (C : Set (Fin m → ZMod p)) :
    lowWeightSubcode C = {c ∈ C | hammingNorm c ≤ 1} := by rfl

@[simp, grind =]
theorem mem_lowWeightSubcode {p m : ℕ} {C : Set (Fin m → ZMod p)} {c : Fin m → ZMod p} :
    c ∈ lowWeightSubcode C ↔ c ∈ C ∧ hammingNorm c ≤ 1 := by rfl

/-- The low-weight subcode $\mathcal{S}$ is always a subset of $C$. -/
theorem lowWeightSubcode_subset {p m : ℕ} (C : Set (Fin m → ZMod p)) :
    lowWeightSubcode C ⊆ C := fun _ hc ↦ hc.1

/-- A subset $\tilde{C} \subseteq C \setminus \mathcal{S}$ is a weight- and sign-reduced code for
$C \subseteq \mathbb{F}_p^m$ (Definition 1) if it contains no codewords of Hamming weight at most
$1$ and contains exactly one of $\{c, -c\}$ for every codeword $c \in C \setminus \mathcal{S}$. -/
def IsReducedCode {p m : ℕ} (C C_tilde : Set (Fin m → ZMod p)) : Prop :=
  C_tilde ⊆ C \ lowWeightSubcode C ∧
    (∀ c ∈ C \ lowWeightSubcode C, c ∈ C_tilde ∨ -c ∈ C_tilde) ∧
    (∀ c ∈ C_tilde, -c ∉ C_tilde)

/-- Definitional expansion of `IsReducedCode`. -/
theorem isReducedCode_def {p m : ℕ} (C C_tilde : Set (Fin m → ZMod p)) :
    IsReducedCode C C_tilde =
      (C_tilde ⊆ C \ lowWeightSubcode C ∧
        (∀ c ∈ C \ lowWeightSubcode C, c ∈ C_tilde ∨ -c ∈ C_tilde) ∧
        (∀ c ∈ C_tilde, -c ∉ C_tilde)) := by rfl

@[simp, grind =]
theorem isReducedCode_iff {p m : ℕ} {C C_tilde : Set (Fin m → ZMod p)} :
    IsReducedCode C C_tilde ↔
      C_tilde ⊆ C \ lowWeightSubcode C ∧
        (∀ c ∈ C \ lowWeightSubcode C, c ∈ C_tilde ∨ -c ∈ C_tilde) ∧
        (∀ c ∈ C_tilde, -c ∉ C_tilde) := by rfl

/-- Canonical construction of the weight- and sign-reduced code $\tilde{\mathcal{C}}$ from
$C \subseteq \mathbb{F}_p^m$. -/
def reducedCode {p m : ℕ} (C : Set (Fin m → ZMod p)) : Set (Fin m → ZMod p) :=
  {c ∈ C \ lowWeightSubcode C |
    -c ∉ C \ lowWeightSubcode C ∨
      ∃ h : (Finset.univ.filter fun i : Fin m ↦ c i ≠ 0).Nonempty,
        0 < fpToReal (c ((Finset.univ.filter fun i : Fin m ↦ c i ≠ 0).min' h))}

private lemma support_neg_eq {p m : ℕ} (c : Fin m → ZMod p) :
    (Finset.univ.filter fun i : Fin m ↦ (-c) i ≠ 0) =
      Finset.univ.filter fun i : Fin m ↦ c i ≠ 0 := by
  ext i; simp

private lemma hammingNorm_neg_eq {p m : ℕ} (c : Fin m → ZMod p) :
    hammingNorm (-c) = hammingNorm c := by
  change (Finset.univ.filter fun i : Fin m ↦ (-c) i ≠ 0).card =
    (Finset.univ.filter fun i : Fin m ↦ c i ≠ 0).card
  rw [support_neg_eq]

private lemma support_nonempty_of_mem_diff_lowWeightSubcode {p m : ℕ}
    {C : Set (Fin m → ZMod p)} {c : Fin m → ZMod p}
    (hc : c ∈ C \ lowWeightSubcode C) :
    (Finset.univ.filter fun i : Fin m ↦ c i ≠ 0).Nonempty := by
  have hnorm : 1 < hammingNorm c := by
    have hnot : ¬ (hammingNorm c ≤ 1) := fun hle ↦ hc.2 ⟨hc.1, hle⟩
    omega
  exact Finset.card_pos.mp (lt_trans Nat.zero_lt_one hnorm)

/-- For odd $p$, `reducedCode C` satisfies `IsReducedCode C (reducedCode C)`. -/
theorem isReducedCode_reducedCode {p m : ℕ} (hp : Odd p)
    (C : Set (Fin m → ZMod p)) : IsReducedCode C (reducedCode C) := by
  have hp_pos : 0 < p := Odd.pos hp
  have : NeZero p := ⟨by omega⟩
  refine ⟨fun _ hc ↦ hc.1, ?_, ?_⟩
  · intro c hc
    by_cases hneg : -c ∈ C \ lowWeightSubcode C
    · have hne : (Finset.univ.filter fun i : Fin m ↦ c i ≠ 0).Nonempty :=
        support_nonempty_of_mem_diff_lowWeightSubcode hc
      let i₀ : Fin m := (Finset.univ.filter fun i : Fin m ↦ c i ≠ 0).min' hne
      have hi₀_mem : i₀ ∈ Finset.univ.filter fun i : Fin m ↦ c i ≠ 0 := Finset.min'_mem _ hne
      have hci₀_ne : c i₀ ≠ 0 := (Finset.mem_filter.mp hi₀_mem).2
      have hreal_ne : fpToReal (c i₀) ≠ 0 := (fpToReal_eq_zero_iff (c i₀)).not.mpr hci₀_ne
      rcases lt_or_gt_of_ne hreal_ne with hlt | hgt
      · right
        refine ⟨hneg, Or.inr ?_⟩
        have hne_neg : (Finset.univ.filter fun i : Fin m ↦ (-c) i ≠ 0).Nonempty := by
          rwa [support_neg_eq]
        refine ⟨hne_neg, ?_⟩
        have hmin_eq : (Finset.univ.filter fun i : Fin m ↦ (-c) i ≠ 0).min' hne_neg = i₀ := by
          dsimp [i₀]; congr 1; exact support_neg_eq c
        rw [hmin_eq, Pi.neg_apply, fpToReal_neg hp]
        linarith
      · left; exact ⟨hc, Or.inr ⟨hne, hgt⟩⟩
    · left; exact ⟨hc, Or.inl hneg⟩
  · intro c hc hneg_mem
    have hc_diff : c ∈ C \ lowWeightSubcode C := hc.1
    have hneg_diff : -c ∈ C \ lowWeightSubcode C := hneg_mem.1
    have hne : (Finset.univ.filter fun i : Fin m ↦ c i ≠ 0).Nonempty :=
      support_nonempty_of_mem_diff_lowWeightSubcode hc_diff
    let i₀ : Fin m := (Finset.univ.filter fun i : Fin m ↦ c i ≠ 0).min' hne
    have hpos₁ : 0 < fpToReal (c i₀) := by
      rcases hc.2 with hnot | ⟨_, hpos⟩
      · exact False.elim (hnot hneg_diff)
      · exact hpos
    have hpos₂ : 0 < fpToReal ((-c) i₀) := by
      rcases hneg_mem.2 with hnot | ⟨hne_neg, hpos⟩
      · rw [neg_neg] at hnot; exact False.elim (hnot hc_diff)
      · have hmin_eq : (Finset.univ.filter fun i : Fin m ↦ (-c) i ≠ 0).min' hne_neg = i₀ := by
          dsimp [i₀]; congr 1; exact support_neg_eq c
        rwa [hmin_eq] at hpos
    rw [Pi.neg_apply, fpToReal_neg hp] at hpos₂
    linarith

/-- Any two reduced codes $C_1, C_2$ of the same code $C \subseteq \mathbb{F}_p^m$ have the same
cardinality. -/
theorem natCard_eq_of_isReducedCode {p m : ℕ} {C C₁ C₂ : Set (Fin m → ZMod p)}
    (h₁ : IsReducedCode C C₁) (h₂ : IsReducedCode C C₂) :
    Nat.card C₁ = Nat.card C₂ := by
  classical
  have hf : ∀ c : C₁, (if c.1 ∈ C₂ then c.1 else -c.1) ∈ C₂ := by
    rintro ⟨c, hc₁⟩
    by_cases hc₂ : c ∈ C₂
    · simp [hc₂]
    · simp only [hc₂, ↓reduceIte]
      exact (h₂.2.1 c (h₁.1 hc₁)).resolve_left hc₂
  have hg : ∀ d : C₂, (if d.1 ∈ C₁ then d.1 else -d.1) ∈ C₁ := by
    rintro ⟨d, hd₂⟩
    by_cases hd₁ : d ∈ C₁
    · simp [hd₁]
    · simp only [hd₁, ↓reduceIte]
      exact (h₁.2.1 d (h₂.1 hd₂)).resolve_left hd₁
  refine Nat.card_congr
    { toFun := fun c ↦ ⟨if c.1 ∈ C₂ then c.1 else -c.1, hf c⟩
      invFun := fun d ↦ ⟨if d.1 ∈ C₁ then d.1 else -d.1, hg d⟩
      left_inv := fun ⟨c, hc₁⟩ ↦ Subtype.ext <| by
        by_cases hc₂ : c ∈ C₂ <;> simp [hc₂, hc₁, h₁.2.2 c hc₁]
      right_inv := fun ⟨d, hd₂⟩ ↦ Subtype.ext <| by
        by_cases hd₁ : d ∈ C₁ <;> simp [hd₁, hd₂, h₂.2.2 d hd₂] }

/-- If a code $C \subseteq \mathbb{F}_p^m$ ($p > 0$) is closed under negation, then any reduced
code $\tilde{C}$ of $C$ satisfies $2 |\tilde{C}| = |C| - |\mathcal{S}|$. -/
theorem two_mul_natCard_of_isReducedCode_of_neg_mem {p m : ℕ} [NeZero p]
    {C C_tilde : Set (Fin m → ZMod p)} (hred : IsReducedCode C C_tilde)
    (hneg : ∀ c ∈ C, -c ∈ C) :
    2 * Nat.card C_tilde = Nat.card C - Nat.card (lowWeightSubcode C) := by
  classical
  have hdisj : Disjoint C_tilde ((Neg.neg : (Fin m → ZMod p) → (Fin m → ZMod p)) '' C_tilde) := by
    rw [Set.disjoint_left]
    rintro c hc ⟨c', hc', rfl⟩
    exact hred.2.2 c' hc' hc
  have hunion : C \ lowWeightSubcode C =
      C_tilde ∪ ((Neg.neg : (Fin m → ZMod p) → (Fin m → ZMod p)) '' C_tilde) := by
    ext c
    simp only [Set.mem_union, Set.mem_image]
    constructor
    · intro hc
      rcases hred.2.1 c hc with h | h
      · exact Or.inl h
      · exact Or.inr ⟨-c, h, neg_neg c⟩
    · rintro (hc | ⟨c', hc', rfl⟩)
      · exact hred.1 hc
      · have hc'_diff := hred.1 hc'
        refine ⟨hneg c' hc'_diff.1, fun hlow ↦ hc'_diff.2 ⟨hc'_diff.1, ?_⟩⟩
        have hnorm := hlow.2
        rwa [hammingNorm_neg_eq] at hnorm
  have hcard_union : (C \ lowWeightSubcode C).ncard = 2 * C_tilde.ncard := by
    rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ neg_injective, two_mul]
  have hcard_diff : (C \ lowWeightSubcode C).ncard = C.ncard - (lowWeightSubcode C).ncard :=
    Set.ncard_sdiff (lowWeightSubcode_subset C)
  simp only [Nat.card_coe_set_eq]
  omega

/-- If a code $C \subseteq \mathbb{F}_p^m$ over odd $p$ is closed under negation, then the
canonical reduced code `reducedCode C` satisfies $2 |\tilde{\mathcal{C}}| = |C| - |\mathcal{S}|$. -/
theorem two_mul_natCard_reducedCode_of_neg_mem {p m : ℕ} (hp : Odd p)
    {C : Set (Fin m → ZMod p)} (hneg : ∀ c ∈ C, -c ∈ C) :
    2 * Nat.card (reducedCode C) = Nat.card C - Nat.card (lowWeightSubcode C) := by
  have hp_pos : 0 < p := Odd.pos hp
  have : NeZero p := ⟨by omega⟩
  exact two_mul_natCard_of_isReducedCode_of_neg_mem (isReducedCode_reducedCode hp C) hneg

/-- Given odd $p$, a nonempty code $C \subseteq \mathbb{F}_p^m$ of covering radius at most $r$,
and a reduced code $\tilde{C}$ of $C$, `protocolOfFpCoveringCode` constructs an
$\mathcal{A}_p$-protocol of parameters $(m, m + |\tilde{C}|, r + 1)$ using the systematic
encoding matrix $M = [I_m \mid B]$ whose columns $B$ are the $\mathbb{R}$-representations of
codewords in $\tilde{C}$. -/
noncomputable def protocolOfFpCoveringCode {p m r : ℕ} [NeZero p] (hp : Odd p)
    {C C_tilde : Set (Fin m → ZMod p)} (hC : C.Nonempty) (hr : TauCeti.coveringRadius C ≤ r)
    (hred : IsReducedCode C C_tilde) :
    Protocol (coeffSetFp p) m (m + Nat.card C_tilde) (r + 1) := by
  classical
  let eC : Fin (Nat.card C_tilde) ≃ C_tilde := (Finite.equivFin C_tilde).symm
  let B : Fin (Nat.card C_tilde) → Fin m → ℝ := fun idx i ↦ fpToReal ((eC idx).1 i)
  refine
    { encodingMatrix := systematicAugmentedMatrix B
      isSystematic := isSystematicMatrix_systematicAugmentedMatrix B
      recover := fun w hw ↦ ?_ }
  have hsurj : ∀ i : Fin m, ∃ z : ZMod p, fpToReal z = w i := fun i ↦ by
    have hmem : w i ∈ Set.range (fpToReal (p := p)) := by rw [surjOn_fpToReal hp]; exact hw i
    exact hmem
  choose w_bar hw_bar using hsurj
  obtain ⟨c, hcC, hball⟩ := (TauCeti.coveringRadius_le_iff hC).mp hr w_bar
  rw [TauCeti.mem_hammingBall, hammingDist_comm] at hball
  by_cases hlow : c ∈ lowWeightSubcode C
  · refine canRecoverWithinAccess_systematicAugmentedMatrix_of_card_support_le B w ?_
    have hsupp : (Finset.univ.filter fun i : Fin m ↦ w i ≠ 0) =
        Finset.univ.filter fun i : Fin m ↦ w_bar i ≠ 0 := by
      ext i; simp [← hw_bar i, fpToReal_eq_zero_iff]
    rw [hsupp]
    change hammingNorm w_bar ≤ r + 1
    calc
      hammingNorm w_bar = hammingDist w_bar 0 := (hammingDist_zero_right w_bar).symm
      _ ≤ hammingDist w_bar c + hammingDist c 0 := hammingDist_triangle w_bar c 0
      _ = hammingDist w_bar c + hammingNorm c := by rw [hammingDist_zero_right]
      _ ≤ r + 1 := Nat.add_le_add hball hlow.2
  · have hc_diff : c ∈ C \ lowWeightSubcode C := ⟨hcC, hlow⟩
    rcases hred.2.1 c hc_diff with hc_tilde | hneg_tilde
    · let idx : Fin (Nat.card C_tilde) := eC.symm ⟨c, hc_tilde⟩
      have hB : ∀ i : Fin m, B idx i = fpToReal (c i) := fun i ↦
        congrArg (fun u : C_tilde ↦ fpToReal (u.1 i)) (eC.apply_symm_apply ⟨c, hc_tilde⟩)
      refine canRecoverWithinAccess_systematicAugmentedMatrix_of_signed_col B w idx 1 ?_
      have hfilter : (Finset.univ.filter fun i : Fin m ↦ w i ≠ 1 * B idx i) =
          Finset.univ.filter fun i : Fin m ↦ w_bar i ≠ c i := by
        ext i; simp [hB i, ← hw_bar i, fpToReal_injective.ne_iff]
      rw [hfilter]; exact hball
    · let idx : Fin (Nat.card C_tilde) := eC.symm ⟨-c, hneg_tilde⟩
      have hB : ∀ i : Fin m, B idx i = -fpToReal (c i) := fun i ↦ by
        have h1 : B idx i = fpToReal ((-c) i) :=
          congrArg (fun u : C_tilde ↦ fpToReal (u.1 i)) (eC.apply_symm_apply ⟨-c, hneg_tilde⟩)
        rw [h1, Pi.neg_apply, fpToReal_neg hp]
      refine canRecoverWithinAccess_systematicAugmentedMatrix_of_signed_col B w idx (-1) ?_
      have hfilter : (Finset.univ.filter fun i : Fin m ↦ w i ≠ (-1) * B idx i) =
          Finset.univ.filter fun i : Fin m ↦ w_bar i ≠ c i := by
        ext i; simp [hB i, ← hw_bar i, fpToReal_injective.ne_iff]
      rw [hfilter]; exact hball

/-- For odd $p$, any nonempty code $C \subseteq \mathbb{F}_p^m$ ($m > 0$) with covering radius at
most $r$ and reduced code $\tilde{C}$ yields the $\mathcal{A}_p$-feasible pair
$((m + |\tilde{C}|) / m, (r + 1) / m)$. -/
theorem isFeasiblePair_coeffSetFp_of_odd_isReducedCode {p m r : ℕ} [NeZero p] (hp : Odd p)
    (hm : 0 < m) {C C_tilde : Set (Fin m → ZMod p)} (hC : C.Nonempty)
    (hr : TauCeti.coveringRadius C ≤ r) (hred : IsReducedCode C C_tilde) :
    IsFeasiblePair (coeffSetFp p) (((m : ℝ) + (Nat.card C_tilde : ℝ)) / (m : ℝ))
      (((r : ℝ) + 1) / (m : ℝ)) := by
  simpa [Nat.cast_add] using
    isFeasiblePair_of_protocol hm (protocolOfFpCoveringCode hp hC hr hred)

/-- **Theorem 2** (`\label{theorem:Fp}`, general reduced code): for prime $p > 2$, any nonempty
code $C \subseteq \mathbb{F}_p^m$ ($m > 0$) with covering radius at most $r$ and reduced code
$\tilde{C}$ yields the $\mathcal{A}_p$-feasible pair $((m + |\tilde{C}|) / m, (r + 1) / m)$. -/
theorem isFeasiblePair_coeffSetFp_of_isReducedCode {p m r : ℕ} [NeZero p]
    (hp : Nat.Prime p) (hp2 : 2 < p) (hm : 0 < m) {C C_tilde : Set (Fin m → ZMod p)}
    (hC : C.Nonempty) (hr : TauCeti.coveringRadius C ≤ r) (hred : IsReducedCode C C_tilde) :
    IsFeasiblePair (coeffSetFp p) (((m : ℝ) + (Nat.card C_tilde : ℝ)) / (m : ℝ))
      (((r : ℝ) + 1) / (m : ℝ)) :=
  isFeasiblePair_coeffSetFp_of_odd_isReducedCode (hp.odd_of_ne_two (by omega)) hm hC hr hred

/-- For odd $p$ and any nonempty code $C \subseteq \mathbb{F}_p^m$ ($m > 0$), the pair
$((m + |\mathrm{reducedCode}(C)|) / m, (\mathrm{coveringRadius}(C) + 1) / m)$ is
$\mathcal{A}_p$-feasible. -/
theorem isFeasiblePair_coeffSetFp_of_odd_coveringCode {p m : ℕ} [NeZero p] (hp : Odd p)
    (hm : 0 < m) {C : Set (Fin m → ZMod p)} (hC : C.Nonempty) :
    IsFeasiblePair (coeffSetFp p) (((m : ℝ) + (Nat.card (reducedCode C) : ℝ)) / (m : ℝ))
      (((TauCeti.coveringRadius C : ℝ) + 1) / (m : ℝ)) :=
  isFeasiblePair_coeffSetFp_of_odd_isReducedCode hp hm hC le_rfl (isReducedCode_reducedCode hp C)

/-- **Theorem 2**: for prime $p > 2$ and any nonempty code
$C \subseteq \mathbb{F}_p^m$ ($m > 0$), the pair
$((m + |\tilde{\mathcal{C}}|) / m, (r + 1) / m)$ is $\mathcal{A}_p$-feasible. -/
theorem isFeasiblePair_coeffSetFp_of_coveringCode {p m : ℕ} [NeZero p]
    (hp : Nat.Prime p) (hp2 : 2 < p) (hm : 0 < m) {C : Set (Fin m → ZMod p)} (hC : C.Nonempty) :
    IsFeasiblePair (coeffSetFp p) (((m : ℝ) + (Nat.card (reducedCode C) : ℝ)) / (m : ℝ))
      (((TauCeti.coveringRadius C : ℝ) + 1) / (m : ℝ)) :=
  isFeasiblePair_coeffSetFp_of_odd_coveringCode (hp.odd_of_ne_two (by omega)) hm hC

/-- **Corollary 1 (repaired)**: for any nonempty ternary code
$C \subseteq \mathbb{F}_3^m$ ($m > 0$) with covering radius at most $r$, the pair
$((m + |\tilde{\mathcal{C}}|) / m, (r + 1) / m)$ is $\{0, 1, -1\}$-feasible. -/
theorem isFeasiblePair_ternary_of_coveringRadius_le {m r : ℕ} (hm : 0 < m)
    {C : Set (Fin m → ZMod 3)} (hC : C.Nonempty) (hr : TauCeti.coveringRadius C ≤ r) :
    IsFeasiblePair ({0, 1, -1} : Set ℝ)
      (((m : ℝ) + (Nat.card (reducedCode C) : ℝ)) / (m : ℝ))
      (((r : ℝ) + 1) / (m : ℝ)) := by
  rw [← coeffSetFp_three]
  exact isFeasiblePair_coeffSetFp_of_isReducedCode Nat.prime_three (by decide) hm hC hr
    (isReducedCode_reducedCode (by decide) C)

/-- **Corollary 1 (repaired)**: for any nonempty ternary code
$C \subseteq \mathbb{F}_3^m$ ($m > 0$), the pair
$((m + |\tilde{\mathcal{C}}|) / m, (\mathrm{coveringRadius}(C) + 1) / m)$ is
$\{0, 1, -1\}$-feasible. -/
theorem isFeasiblePair_ternary_of_coveringCode {m : ℕ} (hm : 0 < m)
    {C : Set (Fin m → ZMod 3)} (hC : C.Nonempty) :
    IsFeasiblePair ({0, 1, -1} : Set ℝ)
      (((m : ℝ) + (Nat.card (reducedCode C) : ℝ)) / (m : ℝ))
      (((TauCeti.coveringRadius C : ℝ) + 1) / (m : ℝ)) :=
  isFeasiblePair_ternary_of_coveringRadius_le hm hC le_rfl

/-- At block length $m = 1$, every word in $\mathbb{F}_3^1$ has Hamming weight at most $1$, so the
reduced code of $C = \mathbb{F}_3^1$ is empty. -/
@[simp]
theorem reducedCode_univ_fin_one_zmod_three :
    reducedCode (Set.univ : Set (Fin 1 → ZMod 3)) = ∅ := by
  ext c
  simp only [reducedCode, Set.mem_sdiff, Set.mem_univ, mem_lowWeightSubcode, true_and,
    Set.mem_empty_iff_false, iff_false]
  intro h
  exact h.1 hammingNorm_le_card_fintype

/-- **Corollary 1 literal-text disproof (Erratum 1)**: for $m = 1$ and $C = \mathbb{F}_3^1$, the
printed ratio $((1 + |\tilde{C}|) / 3, (\mathrm{coveringRadius}(C) + 1) / 1) = (1/3, 1)$ with
denominator $p = 3$ is not $\{0, 1, -1\}$-feasible. -/
theorem not_isFeasiblePair_ternary_univ_div_three :
    ¬ IsFeasiblePair ({0, 1, -1} : Set ℝ)
      (((1 : ℝ) + (Nat.card (reducedCode (Set.univ : Set (Fin 1 → ZMod 3))) : ℝ)) / 3)
      (((TauCeti.coveringRadius (Set.univ : Set (Fin 1 → ZMod 3)) : ℝ) + 1) / 1) := by
  intro hfeas
  have h1 : 1 ≤ ((1 : ℝ) + (Nat.card (reducedCode (Set.univ : Set (Fin 1 → ZMod 3))) : ℝ)) / 3 :=
    one_le_fst_of_isFeasiblePair hfeas
  rw [reducedCode_univ_fin_one_zmod_three, Nat.card_of_isEmpty] at h1
  norm_num at h1

end FpCoveringScheme

end Papers.arxiv_2405_05845
