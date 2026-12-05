module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Donald M. Davis, W. Stephen Wilson, "The
   cohomology of the connective spectra for {K}-theory revisited", arXiv:2401.06615,
   https://arxiv.org/abs/2401.06615. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06615.SteenrodProps
public import Papers.arxiv_2401_06615.Injectivity

/-!
# Surjectivity of the Davis–Wilson Basis, ABP Isomorphism, and Excess Reduction

Formalizes Section 4 (Surjectivity), the Anderson–Brown–Peterson cyclic-module isomorphism on
$H^*(bo) = \mathcal{A}//\mathcal{A}_1$, and the excess-reduction lemma of Donald M. Davis and
W. Stephen Wilson, *The cohomology of the connective spectra for K-theory revisited*
(`arXiv:2401.06615`).

## Main declarations

- `intermedWord`, `two_pow_length_le_of_admissible`, `length_le_of_admissible_two_pow_add_one`,
  `induction_intermed_graded`, `lemma_stringk_graded`, `lemma_stringk`,
  `headLeIn_two_pow_add_one_le`.
- `boSpanWeight`, `isAdmissibleMultiIndex_append_of_head_le`, `boSpanWeight_append_lt`,
  `exists_rightmost_isPowTwoAddOne_split`, `boBasis_span_eq_top`, `boBasis`, `boBasis_apply`,
  `theorem_bo_main`.
- `boToBSpinThom_injective`, `bo_abp_cyclic_equiv`, `bo_abp_cyclic_equiv_apply`,
  `bo_abp_cyclic_equiv_one`.
- `two_le_natExcess_of_admissible_two_pow_add_one`, `natExcess_le_sub_two_of_headLe`,
  `lemma_excess_graded`, `lemma_excess`.

## Source correspondence

`final.tex:587-593, 603-781` (`arXiv:2401.06615`, NYJM 30 (2024),
513–520):
- Cyclic-module isomorphism (`final.tex:587-593`): `boToBSpinThom_injective`,
  `bo_abp_cyclic_equiv`.
- Induction `\label{intermed}` (`final.tex:677-691`, proof `694-749`): `intermedWord`,
  `length_le_of_admissible_two_pow_add_one`, `induction_intermed_graded`.
- Lemma `\label{stringk}` (`final.tex:622-627`, proof `647-753`): `lemma_stringk_graded`,
  `lemma_stringk`, `headLeIn_two_pow_add_one_le`.
- Proof of Theorem `\label{main}` for $H^*(bo)$ (`final.tex:353-355, 629-645`): `boSpanWeight`,
  `boSpanWeight_append_lt`, `boBasis_span_eq_top`, `boBasis`, `theorem_bo_main`.
- Lemma `\label{excess}` (`final.tex:764-768`, proof `770-781`, remark `392-393`):
  `two_le_natExcess_of_admissible_two_pow_add_one`, `natExcess_le_sub_two_of_headLe`,
  `lemma_excess_graded`, `lemma_excess`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06615

open AlgebraicTopology PaperLib.AlgebraicTopology MvPolynomial DirectSum
open scoped AlgebraicTopology

/-! ### Part 1: Induction `intermed` and Lemma `stringk` -/

/-- Intermediate Steenrod multi-index sending `[i₀, …, i_k]` to
`[2^n + i₀, 2^(n-1) + i₁, …, 2^(n-k) + i_k, 2^(n-k) + 1]`. -/
def intermedWord (n : ℕ) : List ℕ → List ℕ
  | [] => []
  | [i] => [2 ^ n + i, 2 ^ n + 1]
  | i :: j :: L' => (2 ^ n + i) :: intermedWord (n - 1) (j :: L')

/-- Definitional unfolding of `intermedWord`. -/
lemma intermedWord_def (n : ℕ) (L : List ℕ) :
    intermedWord n L = match L with
      | [] => []
      | [i] => [2 ^ n + i, 2 ^ n + 1]
      | i :: j :: L' => (2 ^ n + i) :: intermedWord (n - 1) (j :: L') := by
  cases L with
  | nil => rw [intermedWord]
  | cons i L' => cases L' <;> rw [intermedWord]

/-- Evaluation of `intermedWord` on `[]`. -/
@[simp, grind =]
theorem intermedWord_nil (n : ℕ) : intermedWord n [] = [] := by
  rw [intermedWord_def]

/-- Evaluation of `intermedWord` on a singleton `[i]`. -/
@[simp, grind =]
theorem intermedWord_singleton (n i : ℕ) :
    intermedWord n [i] = [2 ^ n + i, 2 ^ n + 1] := by
  rw [intermedWord_def]

/-- Cons-cons recursion for `intermedWord`. -/
@[simp, grind =]
theorem intermedWord_cons_cons (n i j : ℕ) (L' : List ℕ) :
    intermedWord n (i :: j :: L') = (2 ^ n + i) :: intermedWord (n - 1) (j :: L') := by
  rw [intermedWord_def]

/-- For every admissible multi-index `m :: L`, `2 ^ L.length ≤ m`. -/
theorem two_pow_length_le_of_admissible {m : ℕ} {L : List ℕ}
    (h : IsAdmissibleMultiIndex 2 (m :: L)) : 2 ^ L.length ≤ m := by
  induction L generalizing m with
  | nil => exact ((isAdmissibleMultiIndex_iff 2 [m]).mp h).1 m List.mem_cons_self
  | cons i L' ih =>
    obtain ⟨_, _, hstep, hadm⟩ := (isAdmissibleMultiIndex_cons_cons_iff 2 m i L').mp h
    have h2 : 2 * i ≤ m := (isAdmissibleStep_iff 2 m i).mp hstep
    have hih := ih hadm
    rw [List.length_cons, pow_succ']
    omega

/-- In any admissible multi-index `(2 ^ (n + 1) + 1) :: L`, the tail length satisfies
`L.length ≤ n + 1`. -/
theorem length_le_of_admissible_two_pow_add_one {n : ℕ} {L : List ℕ}
    (h : IsAdmissibleMultiIndex 2 ((2 ^ (n + 1) + 1) :: L)) : L.length ≤ n + 1 := by
  have hpow := two_pow_length_le_of_admissible h
  have hle : 2 ^ L.length ≤ 2 ^ (n + 1) := by
    rcases Nat.eq_zero_or_pos L.length with h0 | hpos
    · rw [h0, pow_zero]; exact Nat.one_le_two_pow
    · obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
      have heven : 2 ∣ 2 ^ L.length := by rw [hk, pow_succ']; exact dvd_mul_right 2 _
      rcases eq_or_lt_of_le hpow with heq | hlt
      · exact absurd (heq ▸ heven) (by omega)
      · omega
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle

private lemma natCast_zmod2_val_mul (c : ZMod 2) (x : ModTwoSteenrodAlgebra) :
    ((c.val : ℕ) : ModTwoSteenrodAlgebra) * x = c • x := by
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_zmod_val]

private lemma steenrodSqGen_two_pow_add_mul_two_pow_add_one
    (n i₀ : ℕ) (hi₀_pos : 0 < i₀) (hi₀_le : i₀ ≤ 2 ^ n) (L' : List ℕ)
    (hL' : IsAdmissibleMultiIndex 2 (i₀ :: L')) :
    ∃ R ∈ steenrodDegSubmodule (2 ^ (n + 1) + 1 + multiIndexDegree (i₀ :: L')) ⊓
      headLe (2 ^ (n + 1)),
      steenrodSqGen (2 ^ n + i₀) * steenrodSqGen (2 ^ n + 1) * steenrodWord L' =
        steenrodWord ((2 ^ (n + 1) + 1) :: i₀ :: L') + R := by
  set a := 2 ^ n + i₀
  set b := 2 ^ n + 1
  have had := satisfiesAdemRelations_steenrodSqGen.adem (a := a) (b := b) (by positivity)
    (by dsimp [a, b]; omega)
  have ha_half_le : a / 2 ≤ 2 ^ n := by dsimp [a]; omega
  have hi₀_mem : i₀ ∈ Finset.range (a / 2 + 1) := Finset.mem_range.mpr (by dsimp [a]; omega)
  have hmul : steenrodSqGen a * steenrodSqGen b * steenrodWord L' =
      ∑ c ∈ Finset.range (a / 2 + 1),
        (ademCoeff a b c) • (steenrodSqGen (a + b - c) * steenrodSqGen c * steenrodWord L') := by
    rw [had, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [natCast_zmod2_val_mul, smul_mul_assoc]
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
  have hi₀_term : (ademCoeff a b i₀) •
      (steenrodSqGen (a + b - i₀) * steenrodSqGen i₀ * steenrodWord L') =
      steenrodWord ((2 ^ (n + 1) + 1) :: i₀ :: L') := by
    have hc : ademCoeff a b i₀ = 1 := by
      rw [ademCoeff_def]
      dsimp [a, b]
      rw [show 2 ^ n + i₀ - 2 * i₀ = 2 ^ n - i₀ by omega, Nat.choose_self, Nat.cast_one]
    have hsum : a + b - i₀ = 2 ^ (n + 1) + 1 := by dsimp [a, b]; omega
    rw [hc, one_smul, hsum, mul_assoc, ← steenrodWord_cons, ← steenrodWord_cons]
  let R : ModTwoSteenrodAlgebra := ∑ c ∈ (Finset.range (a / 2 + 1)).erase i₀,
    (ademCoeff a b c) • (steenrodSqGen (a + b - c) * steenrodSqGen c * steenrodWord L')
  refine ⟨R, Submodule.sum_mem _ fun c hc ↦ ?_,
    by rw [hmul, ← Finset.add_sum_erase _ _ hi₀_mem, hi₀_term]⟩
  have hc_ne : c ≠ i₀ := (Finset.mem_erase.mp hc).1
  have hc_half : c ≤ a / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_erase.mp hc).2)
  have hc_le : c ≤ 2 ^ n := le_trans hc_half ha_half_le
  rcases lt_or_gt_of_ne hc_ne with hlt | hgt
  · rw [ademCoeff_of_lt (by dsimp [a, b]; omega), zero_smul]; exact Submodule.zero_mem _
  · refine Submodule.smul_mem _ _ ?_
    have hdeg : multiIndexDegree ((a + b - c) :: c :: L') =
        2 ^ (n + 1) + 1 + multiIndexDegree (i₀ :: L') := by
      simp only [multiIndexDegree_cons]; dsimp [a, b]; omega
    have hcL' : IsAdmissibleMultiIndex 2 (c :: L') := by
      rcases L' with _ | ⟨i₁, L''⟩
      · exact (isAdmissibleMultiIndex_singleton_iff 2 c).mpr ⟨by omega, isAdmissibleMod_two c⟩
      · obtain ⟨_, _, hstep, hadm⟩ := (isAdmissibleMultiIndex_cons_cons_iff 2 i₀ i₁ L'').mp hL'
        have h2 := (isAdmissibleStep_iff 2 i₀ i₁).mp hstep
        exact (isAdmissibleMultiIndex_cons_cons_iff 2 c i₁ L'').mpr
          ⟨by omega, isAdmissibleMod_two c, (isAdmissibleStep_iff 2 c i₁).mpr (by omega), hadm⟩
    have hAdm : IsAdmissibleMultiIndex 2 ((a + b - c) :: c :: L') :=
      (isAdmissibleMultiIndex_cons_cons_iff 2 (a + b - c) c L').mpr
        ⟨by dsimp [a, b]; omega, isAdmissibleMod_two _,
          (isAdmissibleStep_iff 2 _ _).mpr (by dsimp [a, b]; omega), hcL'⟩
    rw [mul_assoc, ← steenrodWord_cons, ← steenrodWord_cons]
    refine ⟨hdeg ▸ steenrodWord_mem_steenrodDegSubmodule _,
      steenrodWord_mem_steenrodHeadLeSubmodule hAdm fun x hx ↦ ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hx
    dsimp [a, b] at *; omega

/-- Graded form of **Induction `intermed`**: for nonempty `L` with `(2 ^ (n + 1) + 1) :: L`
admissible, `steenrodWord (intermedWord n L)` reduces in $\mathcal{A}//\mathcal{A}_1$ to a
homogeneous element in `headLe (2 ^ (n + 1))`, and equals
`steenrodWord ((2 ^ (n + 1) + 1) :: L) + Δ` for some homogeneous `Δ ∈ headLe (2 ^ (n + 1))`. -/
theorem induction_intermed_graded {n : ℕ} {L : List ℕ} (hL_ne : L ≠ [])
    (hAdm : IsAdmissibleMultiIndex 2 ((2 ^ (n + 1) + 1) :: L)) :
    (∃ y ∈ steenrodDegSubmodule (2 ^ (n + 1) + 1 + multiIndexDegree L) ⊓
        headLe (2 ^ (n + 1)),
      steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord (intermedWord n L)) =
        steenrodHopfQuotMap (steenrodSubalgAn 1) y) ∧
    (∃ Δ ∈ steenrodDegSubmodule (2 ^ (n + 1) + 1 + multiIndexDegree L) ⊓
        headLe (2 ^ (n + 1)),
      steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord (intermedWord n L)) =
        steenrodHopfQuotMap (steenrodSubalgAn 1)
          (steenrodWord ((2 ^ (n + 1) + 1) :: L) + Δ)) := by
  induction L generalizing n with
  | nil => exact (hL_ne rfl).elim
  | cons i₀ L' ih =>
    obtain ⟨_, _, hstep0, hAdmL⟩ :=
      (isAdmissibleMultiIndex_cons_cons_iff 2 (2 ^ (n + 1) + 1) i₀ L').mp hAdm
    have hi₀_pos : 0 < i₀ :=
      ((isAdmissibleMultiIndex_iff 2 (i₀ :: L')).mp hAdmL).1 i₀ List.mem_cons_self
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
    have hi₀_le : i₀ ≤ 2 ^ n := by
      have h2 := (isAdmissibleStep_iff 2 (2 ^ (n + 1) + 1) i₀).mp hstep0
      omega
    cases L' with
    | nil =>
      obtain ⟨R, hR_mem, hR_eq⟩ :=
        steenrodSqGen_two_pow_add_mul_two_pow_add_one n i₀ hi₀_pos hi₀_le [] hAdmL
      obtain ⟨z, hz_mem, hz_eq⟩ :=
        proposition_An_graded 1 (2 ^ n) (by rw [Nat.popcount_two_pow])
      have hbasic := proposition_basic_graded (a := 2 ^ n + i₀) hz_mem
      have hdeg : (2 ^ n + i₀) + (2 ^ n + 1) = 2 ^ (n + 1) + 1 + multiIndexDegree [i₀] := by
        simp [multiIndexDegree_cons]; omega
      have hbound : basicBound (2 ^ n + i₀) (2 ^ n) ≤ 2 ^ (n + 1) := by
        rw [basicBound_def]; split_ifs <;> omega
      refine ⟨⟨_, ⟨hdeg ▸ hbasic.1, steenrodHeadLeSubmodule_mono hbound hbasic.2⟩, ?_⟩,
        ⟨R, hR_mem, ?_⟩⟩
      · rw [intermedWord_singleton, steenrodWord_cons, steenrodWord_singleton]
        change steenrodHopfQuotMap (steenrodSubalgAn 1)
            (steenrodSqGen (2 ^ n + i₀) • steenrodSqGen (2 ^ n + 1)) =
          steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodSqGen (2 ^ n + i₀) • z)
        rw [LinearMap.map_smul, LinearMap.map_smul, hz_eq]
      · rw [intermedWord_singleton, steenrodWord_cons, steenrodWord_singleton]
        simpa [steenrodWord_nil, mul_one] using
          congrArg (steenrodHopfQuotMap (steenrodSubalgAn 1)) hR_eq
    | cons i₁ L'' =>
      have hlen := length_le_of_admissible_two_pow_add_one hAdm
      simp only [List.length_cons] at hlen
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      have hmn : m + 1 = n := by omega
      have hAdm_tail : IsAdmissibleMultiIndex 2 ((2 ^ (m + 1) + 1) :: i₁ :: L'') := by
        obtain ⟨_, _, hstep1, hadm1⟩ :=
          (isAdmissibleMultiIndex_cons_cons_iff 2 i₀ i₁ L'').mp hAdmL
        have h21 := (isAdmissibleStep_iff 2 i₀ i₁).mp hstep1
        refine (isAdmissibleMultiIndex_cons_cons_iff 2 (2 ^ (m + 1) + 1) i₁ L'').mpr
          ⟨by positivity, isAdmissibleMod_two _, (isAdmissibleStep_iff 2 _ _).mpr ?_, hadm1⟩
        rw [hmn]; omega
      obtain ⟨⟨y', hy'_mem, hy'_eq⟩, ⟨Δ', hΔ'_mem, hΔ'_eq⟩⟩ :=
        ih (n := m) (List.cons_ne_nil i₁ L'') hAdm_tail
      have hdeg_eq : (2 ^ n + i₀) + (2 ^ (m + 1) + 1 + multiIndexDegree (i₁ :: L'')) =
          2 ^ (n + 1) + 1 + multiIndexDegree (i₀ :: i₁ :: L'') := by
        simp only [multiIndexDegree_cons]; rw [hmn]; omega
      have hbound : basicBound (2 ^ n + i₀) (2 ^ (m + 1)) ≤ 2 ^ (n + 1) := by
        rw [basicBound_def, hmn]; split_ifs <;> omega
      have hy_basic := proposition_basic_graded (a := 2 ^ n + i₀) hy'_mem
      have hΔ'_basic := proposition_basic_graded (a := 2 ^ n + i₀) hΔ'_mem
      have hword_cons : steenrodWord (intermedWord n (i₀ :: i₁ :: L'')) =
          steenrodSqGen (2 ^ n + i₀) * steenrodWord (intermedWord m (i₁ :: L'')) := by
        rw [intermedWord_cons_cons, steenrodWord_cons, show n - 1 = m by omega]
      obtain ⟨R, hR_mem, hR_eq⟩ :=
        steenrodSqGen_two_pow_add_mul_two_pow_add_one n i₀ hi₀_pos hi₀_le (i₁ :: L'') hAdmL
      refine ⟨⟨_, ⟨hdeg_eq ▸ hy_basic.1, steenrodHeadLeSubmodule_mono hbound hy_basic.2⟩, ?_⟩,
        ⟨_, Submodule.add_mem _ hR_mem
          ⟨hdeg_eq ▸ hΔ'_basic.1, steenrodHeadLeSubmodule_mono hbound hΔ'_basic.2⟩, ?_⟩⟩
      · rw [hword_cons]
        change steenrodHopfQuotMap (steenrodSubalgAn 1)
            (steenrodSqGen (2 ^ n + i₀) • steenrodWord (intermedWord m (i₁ :: L''))) =
          steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodSqGen (2 ^ n + i₀) • y')
        rw [LinearMap.map_smul, LinearMap.map_smul, hy'_eq]
      · rw [hword_cons]
        change steenrodHopfQuotMap (steenrodSubalgAn 1)
            (steenrodSqGen (2 ^ n + i₀) • steenrodWord (intermedWord m (i₁ :: L''))) = _
        rw [LinearMap.map_smul, hΔ'_eq, ← LinearMap.map_smul, smul_eq_mul, mul_add,
          steenrodWord_cons, hmn, ← mul_assoc, hR_eq, add_assoc]

/-- Graded form of **Lemma `stringk`**: if `(2 ^ (n + 1) + 1) :: L` is admissible, then in
$\mathcal{A}//\mathcal{A}_1$, `steenrodWord ((2 ^ (n + 1) + 1) :: L)` equals `y` for some
degree-homogeneous `y ∈ headLe (2 ^ (n + 1))`. -/
theorem lemma_stringk_graded {n : ℕ} {L : List ℕ}
    (hJ : IsAdmissibleMultiIndex 2 ((2 ^ (n + 1) + 1) :: L)) :
    ∃ y ∈ steenrodDegSubmodule (multiIndexDegree ((2 ^ (n + 1) + 1) :: L)) ⊓
        headLe (2 ^ (n + 1)),
      steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord ((2 ^ (n + 1) + 1) :: L)) =
        steenrodHopfQuotMap (steenrodSubalgAn 1) y := by
  cases L with
  | nil =>
    obtain ⟨y, hy, heq⟩ :=
      proposition_An_graded 1 (2 ^ (n + 1)) (by rw [Nat.popcount_two_pow])
    exact ⟨y, by simpa [multiIndexDegree_cons, multiIndexDegree_nil] using hy,
      by simpa [steenrodWord_singleton] using heq⟩
  | cons i₀ L' =>
    obtain ⟨⟨y, hy_mem, hy_eq⟩, ⟨Δ, hΔ_mem, hΔ_eq⟩⟩ :=
      induction_intermed_graded (List.cons_ne_nil i₀ L') hJ
    refine ⟨y + Δ, (multiIndexDegree_cons (2 ^ (n + 1) + 1) (i₀ :: L')).symm ▸
      Submodule.add_mem _ hy_mem hΔ_mem, ?_⟩
    rw [map_add, ← hy_eq, hΔ_eq, map_add, add_assoc, zmod2_add_self, add_zero]

/-- **Lemma `stringk`**: if `(2 ^ (n + 1) + 1) :: L` is admissible, then
`[Sq^((2^(n+1)+1) :: L)] ∈ headLeIn (steenrodSubalgAn 1) (2 ^ (n + 1))` in
$\mathcal{A}//\mathcal{A}_1$. -/
theorem lemma_stringk {n : ℕ} {L : List ℕ}
    (hJ : IsAdmissibleMultiIndex 2 ((2 ^ (n + 1) + 1) :: L)) :
    steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord ((2 ^ (n + 1) + 1) :: L)) ∈
      headLeIn (steenrodSubalgAn 1) (2 ^ (n + 1)) := by
  obtain ⟨y, hy, heq⟩ := lemma_stringk_graded hJ
  exact heq ▸ steenrodHopfQuotMap_mem_headLeIn hy.2

/-- Submodule inclusion $T_{2^{n+1}+1} \subseteq T_{2^{n+1}}$ in $\mathcal{A}//\mathcal{A}_1$. -/
theorem headLeIn_two_pow_add_one_le (n : ℕ) :
    headLeIn (steenrodSubalgAn 1) (2 ^ (n + 1) + 1) ≤
      headLeIn (steenrodSubalgAn 1) (2 ^ (n + 1)) := by
  rintro x hx
  rw [mem_headLeIn_iff] at hx
  obtain ⟨θ, hθ, rfl⟩ := hx
  have hrepr : θ = ∑ I ∈ (serreCartanBasis.repr θ).support,
      (serreCartanBasis.repr θ I) • steenrodWord I.1 := by
    have h := serreCartanBasis.linearCombination_repr θ
    rw [Finsupp.linearCombination_apply] at h
    simpa only [Finsupp.sum, serreCartanBasis_apply] using h.symm
  rw [hrepr, map_sum]
  refine Submodule.sum_mem _ fun I hI ↦ ?_
  rw [LinearMap.map_smul_of_tower]
  refine Submodule.smul_mem _ _ ?_
  have hIhead := (mem_steenrodHeadLeSubmodule_iff.mp hθ) I (Finsupp.mem_support_iff.mp hI)
  rcases hIlist : I.1 with _ | ⟨a, L⟩
  · rw [steenrodWord_nil]
    exact steenrodHopfQuotMap_mem_headLeIn (one_mem_headLe _)
  · have ha : a ≤ 2 ^ (n + 1) + 1 := hIhead a (by simp [hIlist])
    rcases lt_or_eq_of_le ha with hlt | heq
    · exact steenrodHopfQuotMap_mem_headLeIn
        (steenrodWord_mem_steenrodHeadLeSubmodule (hIlist ▸ I.2) fun i hi ↦ by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hi; omega)
    · have hAdm : IsAdmissibleMultiIndex 2 ((2 ^ (n + 1) + 1) :: L) := heq ▸ hIlist ▸ I.2
      exact heq ▸ lemma_stringk hAdm

/-! ### Part 2: Spanning, Basis for $H^*(bo)$, and ABP Cyclic-Module Isomorphism -/

/-- Base-`(d + 1)` lexicographic weight on multi-indices `I` of degree `≤ d`. -/
def boSpanWeight (d : ℕ) (I : List ℕ) : ℕ :=
  ∑ t ∈ Finset.range I.length, I.getD t 0 * (d + 1) ^ (d - 1 - t)

/-- Definitional unfolding of `boSpanWeight`. -/
lemma boSpanWeight_def (d : ℕ) (I : List ℕ) :
    boSpanWeight d I = ∑ t ∈ Finset.range I.length, I.getD t 0 * (d + 1) ^ (d - 1 - t) := by
  rw [boSpanWeight]

private lemma list_sum_eq_sum_range_getD (M : List ℕ) :
    M.sum = ∑ t ∈ Finset.range M.length, M.getD t 0 := by
  induction M with
  | nil => simp
  | cons a M' ih =>
    rw [List.sum_cons, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero]
    simp only [List.getD_cons_succ]
    rw [ih, add_comm]

private lemma length_le_multiIndexDegree_of_pos {M : List ℕ} (hpos : ∀ i ∈ M, 0 < i) :
    M.length ≤ multiIndexDegree M := by
  induction M with
  | nil => simp
  | cons a M' ih =>
    have ha : 0 < a := hpos a List.mem_cons_self
    have hih := ih fun i hi ↦ hpos i (List.mem_cons_of_mem a hi)
    rw [List.length_cons, multiIndexDegree_cons]
    omega

private lemma boSpanWeight_append_eq (d : ℕ) (L J : List ℕ) :
    boSpanWeight d (L ++ J) =
      (∑ t ∈ Finset.range L.length, L.getD t 0 * (d + 1) ^ (d - 1 - t)) +
        ∑ s ∈ Finset.range J.length, J.getD s 0 * (d + 1) ^ (d - 1 - (L.length + s)) := by
  rw [boSpanWeight_def, List.length_append, Finset.sum_range_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun t ht ↦ ?_)
    (Finset.sum_congr rfl fun s _ ↦ ?_)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (Finset.mem_range.mp ht),
      ← List.getD_eq_getElem?_getD]
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right L.length s),
      Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

/-- Concatenating prefix `L` with an admissible replacement `k :: K'` having `k ≤ j` preserves
$2$-admissibility whenever `L ++ j :: J'` is admissible. -/
theorem isAdmissibleMultiIndex_append_of_head_le {L : List ℕ} {j k : ℕ} {J' K' : List ℕ}
    (hLJ : IsAdmissibleMultiIndex 2 (L ++ j :: J'))
    (hK : IsAdmissibleMultiIndex 2 (k :: K')) (hkj : k ≤ j) :
    IsAdmissibleMultiIndex 2 (L ++ k :: K') := by
  obtain ⟨hLJ_pos, hLJ_chain, _⟩ := (isAdmissibleMultiIndex_iff 2 (L ++ j :: J')).mp hLJ
  obtain ⟨hK_pos, hK_chain, _⟩ := (isAdmissibleMultiIndex_iff 2 (k :: K')).mp hK
  rw [isAdmissibleMultiIndex_iff]
  refine ⟨fun x hx ↦ ?_, ?_, fun _ _ ↦ isAdmissibleMod_two _⟩
  · rcases List.mem_append.mp hx with hxL | hxK
    · exact hLJ_pos x (List.mem_append_left _ hxL)
    · exact hK_pos x hxK
  · rw [List.isChain_append] at hLJ_chain ⊢
    refine ⟨hLJ_chain.1, hK_chain, fun a ha b hb ↦ ?_⟩
    have hstep := hLJ_chain.2.2 a ha j rfl
    rw [isAdmissibleStep_iff] at hstep ⊢
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb
    omega

/-- Replacing a suffix `j :: J'` of `L ++ j :: J'` by a same-degree positive multi-index `k :: K'`
with `k < j` strictly decreases `boSpanWeight d`. -/
theorem boSpanWeight_append_lt {d : ℕ} {L : List ℕ} {j k : ℕ} {J' K' : List ℕ}
    (hKpos : ∀ i ∈ L ++ k :: K', 0 < i) (hdeg : multiIndexDegree (L ++ k :: K') ≤ d)
    (hkj : k < j) :
    boSpanWeight d (L ++ k :: K') < boSpanWeight d (L ++ j :: J') := by
  rw [boSpanWeight_append_eq, boSpanWeight_append_eq]
  refine Nat.add_lt_add_left ?_ _
  rw [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero]
  rw [List.length_cons, Finset.sum_range_succ', List.getD_cons_zero]
  simp only [List.getD_cons_succ, Nat.add_zero]
  set r := L.length
  have htail_lt :
      ∑ u ∈ Finset.range K'.length, K'.getD u 0 * (d + 1) ^ (d - 1 - (r + (u + 1))) <
        (d + 1) ^ (d - 1 - r) := by
    rcases K' with _ | ⟨u₀, K''⟩
    · simp
    · have hlen := le_trans (length_le_multiIndexDegree_of_pos hKpos) hdeg
      have hr1_lt : r + 1 < d := by
        simp only [List.length_append, List.length_cons] at hlen; dsimp [r]; omega
      have hexp : d - 1 - r = (d - 2 - r) + 1 := by omega
      have hsum_le :
          ∑ u ∈ Finset.range (u₀ :: K'').length,
              (u₀ :: K'').getD u 0 * (d + 1) ^ (d - 1 - (r + (u + 1))) ≤
            (∑ u ∈ Finset.range (u₀ :: K'').length, (u₀ :: K'').getD u 0) *
              (d + 1) ^ (d - 2 - r) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun u _ ↦
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos d) (by omega))
      have hdegK' : ∑ u ∈ Finset.range (u₀ :: K'').length, (u₀ :: K'').getD u 0 ≤ d := by
        rw [← list_sum_eq_sum_range_getD, List.sum_cons]
        simp only [multiIndexDegree_def, List.sum_append, List.sum_cons] at hdeg
        omega
      calc
        ∑ u ∈ Finset.range (u₀ :: K'').length,
            (u₀ :: K'').getD u 0 * (d + 1) ^ (d - 1 - (r + (u + 1)))
          ≤ (∑ u ∈ Finset.range (u₀ :: K'').length, (u₀ :: K'').getD u 0) *
              (d + 1) ^ (d - 2 - r) := hsum_le
        _ ≤ d * (d + 1) ^ (d - 2 - r) := Nat.mul_le_mul_right _ hdegK'
        _ < (d + 1) * (d + 1) ^ (d - 2 - r) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self d) (Nat.one_le_pow _ _ (Nat.succ_pos d))
        _ = (d + 1) ^ (d - 1 - r) := by rw [hexp, pow_succ']
  have h1 : (∑ u ∈ Finset.range K'.length, K'.getD u 0 * (d + 1) ^ (d - 1 - (r + (u + 1)))) +
      k * (d + 1) ^ (d - 1 - r) < (k + 1) * (d + 1) ^ (d - 1 - r) := by
    rw [add_comm k 1, add_mul, one_mul]; exact Nat.add_lt_add_right htail_lt _
  have h2 : (k + 1) * (d + 1) ^ (d - 1 - r) ≤
      (∑ u ∈ Finset.range J'.length, J'.getD u 0 * (d + 1) ^ (d - 1 - (r + (u + 1)))) +
        j * (d + 1) ^ (d - 1 - r) :=
    le_trans (Nat.mul_le_mul_right _ hkj) (Nat.le_add_left _ _)
  exact lt_of_lt_of_le h1 h2

/-- Every list containing an `isPowTwoAddOne` entry splits at its rightmost such entry. -/
theorem exists_rightmost_isPowTwoAddOne_split {I : List ℕ} (hI : ∃ i ∈ I, isPowTwoAddOne i) :
    ∃ (L R : List ℕ) (n : ℕ),
      I = L ++ (2 ^ (n + 1) + 1) :: R ∧ ∀ r ∈ R, ¬ isPowTwoAddOne r := by
  induction I with
  | nil => obtain ⟨_, hmem, _⟩ := hI; simp at hmem
  | cons a I' ih =>
    by_cases hI' : ∃ i ∈ I', isPowTwoAddOne i
    · obtain ⟨L, R, n, hEq, hR⟩ := ih hI'
      exact ⟨a :: L, R, n, by simp [hEq], hR⟩
    · have ha : isPowTwoAddOne a := by
        obtain ⟨i, hi, his⟩ := hI
        rcases List.mem_cons.mp hi with rfl | hi'
        · exact his
        · exact absurd ⟨i, hi', his⟩ hI'
      obtain ⟨m, hm1, hma⟩ := isPowTwoAddOne_iff.mp ha
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm1
      exact ⟨[], I', n, by simp [hma], fun r hr h ↦ hI' ⟨r, hr, h⟩⟩

/-- Spanning of $H^*(bo) = \mathcal{A}//\mathcal{A}_1$ by the Davis–Wilson basis elements indexed
by `boIndex`. -/
theorem boBasis_span_eq_top :
    Submodule.span (ZMod 2)
      (Set.range fun I : boIndex ↦
        steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1.1)) = ⊤ := by
  let S := Submodule.span (ZMod 2)
    (Set.range fun I : boIndex ↦ steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1.1))
  have hadm : ∀ (d w : ℕ) (I : AdmissibleSqIndex),
      multiIndexDegree I.1 = d → boSpanWeight d I.1 = w →
      steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1) ∈ S := by
    intro d w
    induction w using Nat.strong_induction_on with
    | ind w ih =>
      rintro I rfl rfl
      by_cases hpow : ∃ i ∈ I.1, isPowTwoAddOne i
      · obtain ⟨L, R, n, hLR, _⟩ := exists_rightmost_isPowTwoAddOne_split hpow
        have hAdmJ : IsAdmissibleMultiIndex 2 ((2 ^ (n + 1) + 1) :: R) := by
          have hchain := ((isAdmissibleMultiIndex_iff 2 I.1).mp I.2).2.1
          have hpos := ((isAdmissibleMultiIndex_iff 2 I.1).mp I.2).1
          rw [hLR, List.isChain_append] at hchain
          exact (isAdmissibleMultiIndex_iff 2 _).mpr
            ⟨fun x hx ↦ hpos x (hLR ▸ List.mem_append_right _ hx), hchain.2.1,
              fun x _ ↦ isAdmissibleMod_two x⟩
        obtain ⟨y, hy_mem, hy_eq⟩ := lemma_stringk_graded hAdmJ
        have hrepr : y = ∑ K ∈ (serreCartanBasis.repr y).support,
            (serreCartanBasis.repr y K) • steenrodWord K.1 := by
          have h := serreCartanBasis.linearCombination_repr y
          rw [Finsupp.linearCombination_apply] at h
          simpa only [Finsupp.sum, serreCartanBasis_apply] using h.symm
        have hword_eq : steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1) =
            ∑ K ∈ (serreCartanBasis.repr y).support,
              (serreCartanBasis.repr y K) •
                steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord (L ++ K.1)) := by
          have hmul_y : steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1) =
              steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord L * y) := by
            rw [hLR, steenrodWord_append]
            change steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord L • _) =
              steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord L • y)
            rw [LinearMap.map_smul, hy_eq, LinearMap.map_smul]
          rw [hmul_y]
          nth_rw 1 [hrepr, Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun K _ ↦ ?_
          rw [mul_smul_comm, ← steenrodWord_append, LinearMap.map_smul_of_tower]
        rw [hword_eq]
        refine Submodule.sum_mem _ fun K hK ↦ Submodule.smul_mem _ _ ?_
        have hKsupp : serreCartanBasis.repr y K ≠ 0 := Finsupp.mem_support_iff.mp hK
        have hKdeg := (mem_steenrodDegSubmodule_iff.mp hy_mem.1) K hKsupp
        have hKhead := (mem_steenrodHeadLeSubmodule_iff.mp hy_mem.2) K hKsupp
        rcases hKcons : K.1 with _ | ⟨k, K'⟩
        · exfalso
          have hpow_pos : 0 < 2 ^ (n + 1) := by positivity
          rw [hKcons, multiIndexDegree_nil, multiIndexDegree_cons] at hKdeg; omega
        · have hk_le : k ≤ 2 ^ (n + 1) := hKhead k (by simp [hKcons])
          have hLK_adm : IsAdmissibleMultiIndex 2 (L ++ k :: K') :=
            isAdmissibleMultiIndex_append_of_head_le (hLR ▸ I.2) (hKcons ▸ K.2) (by omega)
          have hLK_deg : multiIndexDegree (L ++ k :: K') = multiIndexDegree I.1 := by
            rw [hLR, multiIndexDegree_append, multiIndexDegree_append, ← hKcons, hKdeg]
          have hbo_eq : boSpanWeight (multiIndexDegree I.1) I.1 =
              boSpanWeight (multiIndexDegree I.1) (L ++ (2 ^ (n + 1) + 1) :: R) :=
            congrArg (boSpanWeight (multiIndexDegree I.1)) hLR
          have hw_lt : boSpanWeight (multiIndexDegree I.1) (L ++ k :: K') <
              boSpanWeight (multiIndexDegree I.1) I.1 :=
            hbo_eq ▸ boSpanWeight_append_lt (j := 2 ^ (n + 1) + 1) (J' := R)
              ((isAdmissibleMultiIndex_iff 2 (L ++ k :: K')).mp hLK_adm).1
              (le_of_eq hLK_deg) (by omega)
          exact ih _ hw_lt ⟨L ++ k :: K', hLK_adm⟩ hLK_deg rfl
      · by_cases hbo : boBasisPred I
        · exact Submodule.subset_span ⟨⟨I, hbo⟩, rfl⟩
        · rcases hlst : I.1.getLast? with _ | l
          · exact absurd (boBasisPred_iff.mpr
              ⟨fun i hi h ↦ hpow ⟨i, hi, h⟩, fun i hi ↦ by simp [hlst] at hi⟩) hbo
          · have hlpos : 0 < l :=
              ((isAdmissibleMultiIndex_iff 2 I.1).mp I.2).1 l (List.mem_of_getLast? hlst)
            have hnot4 : ¬ 4 ≤ l := fun hl4 ↦
              hbo (boBasisPred_iff.mpr ⟨fun i hi h ↦ hpow ⟨i, hi, h⟩, fun i hi ↦ by
                rw [hlst, Option.mem_def, Option.some.injEq] at hi; omega⟩)
            have hlne3 : l ≠ 3 := fun hl3 ↦
              hpow ⟨l, List.mem_of_getLast? hlst,
                hl3 ▸ isPowTwoAddOne_iff.mpr ⟨1, le_rfl, by omega⟩⟩
            have hne : I.1 ≠ [] := fun hnil ↦ by simp [hnil] at hlst
            have hdrop : I.1 = I.1.dropLast ++ [l] := by
              have hlast : I.1.getLast hne = l := by
                rw [← Option.some_inj, ← List.getLast?_eq_getLast_of_ne_nil hne, hlst]
              simpa [hlast] using (List.dropLast_append_getLast hne).symm
            have hk_le : ∃ k ≤ 1, l = 2 ^ k := by
              rcases (by omega : l = 1 ∨ l = 2) with rfl | rfl
              · exact ⟨0, by omega, rfl⟩
              · exact ⟨1, by omega, rfl⟩
            obtain ⟨k, hk1, rfl⟩ := hk_le
            have h0 : steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1) = 0 := by
              rw [hdrop, steenrodWord_append, steenrodWord_singleton]
              exact steenrodHopfQuotMap_mul_two_pow_eq_zero hk1 _
            rw [h0]
            exact Submodule.zero_mem _
  rw [eq_top_iff]
  rintro x -
  obtain ⟨θ, rfl⟩ := steenrodHopfQuotMap_surjective (steenrodSubalgAn 1) x
  have hθ : θ ∈ Submodule.span (ZMod 2)
      (Set.range fun I : AdmissibleSqIndex ↦ steenrodWord I.1) := by
    rw [span_admissibleSqIndex_steenrodWord_eq_top]; trivial
  change (steenrodHopfQuotMap (steenrodSubalgAn 1)).restrictScalars (ZMod 2) θ ∈ S
  induction hθ using Submodule.span_induction with
  | mem _ hu =>
    obtain ⟨I, rfl⟩ := hu
    exact hadm (multiIndexDegree I.1) (boSpanWeight (multiIndexDegree I.1) I.1) I rfl rfl
  | zero => simp only [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- The Davis–Wilson admissible basis of $H^*(bo) = \mathcal{A}//\mathcal{A}_1$ over `ZMod 2`. -/
def boBasis : Module.Basis boIndex (ZMod 2) a1Quot :=
  Module.Basis.mk boBasis_linearIndependent (le_of_eq boBasis_span_eq_top.symm)

/-- Basis vector evaluation `boBasis I = [Sq^I]`. -/
@[simp, grind =]
theorem boBasis_apply (I : boIndex) :
    boBasis I = steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1.1) := by
  simp [boBasis]

/-- **Theorem `main` for $H^*(bo)$**: the admissible Steenrod words `Sq^I` indexed by `boIndex`
(no entry `2^n + 1` for `n ≥ 1`, final entry `≥ 4`) form a `ZMod 2`-basis of
$H^*(bo) = \mathcal{A}//\mathcal{A}_1$. -/
theorem theorem_bo_main :
    LinearIndependent (ZMod 2)
      (fun I : boIndex ↦ steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1.1)) ∧
    Submodule.span (ZMod 2)
      (Set.range fun I : boIndex ↦
        steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1.1)) = ⊤ :=
  ⟨boBasis_linearIndependent, boBasis_span_eq_top⟩

/-- The cyclic Thom module map `boToBSpinThom : a1Quot →ₗ[ModTwoSteenrodAlgebra] bspinThom` is
injective, because the `ZMod 2`-basis `boBasis` of `a1Quot` maps to a linearly independent family
in `bspinThom`. -/
theorem boToBSpinThom_injective : Function.Injective boToBSpinThom := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker] at hx
  have hrepr : x = ∑ I ∈ (boBasis.repr x).support, (boBasis.repr x I) • boBasis I := by
    have h := boBasis.linearCombination_repr x
    rw [Finsupp.linearCombination_apply] at h
    exact h.symm
  have hsum : ∑ I ∈ (boBasis.repr x).support,
      (boBasis.repr x I) •
        boToBSpinThom (steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord I.1.1)) = 0 := by
    have h0 := congrArg boToBSpinThom hrepr
    rw [hx, map_sum] at h0
    rw [h0]
    exact Finset.sum_congr rfl fun I _ ↦ by rw [LinearMap.map_smul_of_tower, boBasis_apply]
  have hcoeff : ∀ I ∈ (boBasis.repr x).support, boBasis.repr x I = 0 :=
    (linearIndependent_iff'.mp linearIndependent_boToBSpinThom) _ _ hsum
  have hx0 : boBasis.repr x = 0 := Finsupp.ext fun I ↦
    if hI : I ∈ (boBasis.repr x).support then hcoeff I hI else Finsupp.notMem_support_iff.mp hI
  rw [hrepr, hx0, Finsupp.support_zero, Finset.sum_empty]

/-- **ABP cyclic-module isomorphism**: $\mathcal{A}//\mathcal{A}_1$ is isomorphic as a left
$\mathcal{A}$-module to the cyclic $\mathcal{A}$-submodule $U \cdot \mathcal{A} \subseteq
U \cdot H^*(BSpin)$ generated by the Thom class `bspinThomClass`. -/
def bo_abp_cyclic_equiv :
    a1Quot ≃ₗ[ModTwoSteenrodAlgebra] LinearMap.range boToBSpinThom :=
  LinearEquiv.ofInjective boToBSpinThom boToBSpinThom_injective

/-- Evaluation of `bo_abp_cyclic_equiv` coerced into `bspinThom`. -/
@[simp, grind =]
theorem bo_abp_cyclic_equiv_apply (x : a1Quot) :
    (bo_abp_cyclic_equiv x : bspinThom) = boToBSpinThom x := by
  rw [bo_abp_cyclic_equiv, LinearEquiv.ofInjective_apply]

/-- `bo_abp_cyclic_equiv` maps the generator `[1]` of $\mathcal{A}//\mathcal{A}_1$ to the Thom
class `bspinThomClass`. -/
theorem bo_abp_cyclic_equiv_one :
    (bo_abp_cyclic_equiv (steenrodHopfQuotMap (steenrodSubalgAn 1) 1) : bspinThom) =
      bspinThomClass := by
  rw [bo_abp_cyclic_equiv_apply, boToBSpinThom_mk, one_smul]

/-! ### Part 3: Lemma `excess` -/

private lemma multiIndexDegree_tail_lt_head_of_admissible {m : ℕ} {L : List ℕ}
    (h : IsAdmissibleMultiIndex 2 (m :: L)) : multiIndexDegree L < m := by
  induction L generalizing m with
  | nil =>
    rw [multiIndexDegree_nil]
    exact ((isAdmissibleMultiIndex_iff 2 [m]).mp h).1 m List.mem_cons_self
  | cons i L' ih =>
    obtain ⟨_, _, hstep, hadm⟩ := (isAdmissibleMultiIndex_cons_cons_iff 2 m i L').mp h
    have h2 := (isAdmissibleStep_iff 2 m i).mp hstep
    have hih := ih hadm
    rw [multiIndexDegree_cons]
    omega

/-- Any admissible multi-index `(2 ^ (n + 1) + 1) :: L` has natural excess at least `2`. -/
theorem two_le_natExcess_of_admissible_two_pow_add_one {n : ℕ} {L : List ℕ}
    (hJ : IsAdmissibleMultiIndex 2 ((2 ^ (n + 1) + 1) :: L)) :
    2 ≤ natExcess 2 ((2 ^ (n + 1) + 1) :: L) := by
  rw [natExcess_cons, multiIndexDegree_cons]
  cases L with
  | nil =>
    have hp : 2 ≤ 2 ^ (n + 1) := by
      have : 2 ^ 1 ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    simp only [multiIndexDegree_nil, add_zero]
    omega
  | cons i₀ L' =>
    obtain ⟨_, _, hstep, hadm⟩ :=
      (isAdmissibleMultiIndex_cons_cons_iff 2 (2 ^ (n + 1) + 1) i₀ L').mp hJ
    have h2 := (isAdmissibleStep_iff 2 (2 ^ (n + 1) + 1) i₀).mp hstep
    have heven : 2 ∣ 2 ^ (n + 1) := by rw [pow_succ']; exact dvd_mul_right 2 _
    have hlt := multiIndexDegree_tail_lt_head_of_admissible hadm
    rw [multiIndexDegree_cons]
    omega

/-- Every admissible multi-index `K` of the same degree as `J = (2 ^ (n + 1) + 1) :: L` with
head `≤ 2 ^ (n + 1)` satisfies `natExcess 2 K ≤ natExcess 2 J - 2` and
`natExcess 2 K < natExcess 2 J`. -/
theorem natExcess_le_sub_two_of_headLe {n : ℕ} {L : List ℕ}
    (hJ : IsAdmissibleMultiIndex 2 ((2 ^ (n + 1) + 1) :: L))
    {K : AdmissibleSqIndex}
    (hdeg : multiIndexDegree K.1 = multiIndexDegree ((2 ^ (n + 1) + 1) :: L))
    (hhead : ∀ k ∈ K.1.head?, k ≤ 2 ^ (n + 1)) :
    natExcess 2 K.1 ≤ natExcess 2 ((2 ^ (n + 1) + 1) :: L) - 2 ∧
      natExcess 2 K.1 < natExcess 2 ((2 ^ (n + 1) + 1) :: L) := by
  have h2le := two_le_natExcess_of_admissible_two_pow_add_one hJ
  have hpow_pos : 0 < 2 ^ (n + 1) := by positivity
  rcases hK : K.1 with _ | ⟨k₁, K'⟩
  · exfalso
    rw [hK, multiIndexDegree_nil, multiIndexDegree_cons] at hdeg
    omega
  · have hk₁ : k₁ ≤ 2 ^ (n + 1) := hhead k₁ (by simp [hK])
    have hK_int : (natExcess 2 (k₁ :: K') : ℤ) =
        2 * (k₁ : ℤ) - (multiIndexDegree (k₁ :: K') : ℤ) := by
      have h1 := K.2.coe_natExcess
      rw [hK, multiIndexExcess_cons] at h1
      simpa using h1
    have hJ_int : (natExcess 2 ((2 ^ (n + 1) + 1) :: L) : ℤ) =
        2 * ((2 ^ (n + 1) + 1 : ℕ) : ℤ) -
          (multiIndexDegree ((2 ^ (n + 1) + 1) :: L) : ℤ) := by
      rw [hJ.coe_natExcess, multiIndexExcess_cons]; simp
    have hdeg' : multiIndexDegree (k₁ :: K') = multiIndexDegree ((2 ^ (n + 1) + 1) :: L) :=
      hK ▸ hdeg
    exact ⟨by omega, by omega⟩

/-- Graded form of **Lemma `excess`**: for admissible `J = (2 ^ (n + 1) + 1) :: L`, in
$\mathcal{A}//\mathcal{A}_1$, `steenrodWord J` equals a homogeneous element `y` lying in both
`headLe (2 ^ (n + 1))` and `excessLe (natExcess 2 J - 2)`, with `natExcess 2 K.1 < natExcess 2 J`
for every Serre–Cartan basis summand `K` of `y`. -/
theorem lemma_excess_graded {n : ℕ} {L : List ℕ}
    (hJ : IsAdmissibleMultiIndex 2 ((2 ^ (n + 1) + 1) :: L)) :
    ∃ y ∈ steenrodDegSubmodule (multiIndexDegree ((2 ^ (n + 1) + 1) :: L)) ⊓
        headLe (2 ^ (n + 1)) ⊓ excessLe (natExcess 2 ((2 ^ (n + 1) + 1) :: L) - 2),
      steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord ((2 ^ (n + 1) + 1) :: L)) =
        steenrodHopfQuotMap (steenrodSubalgAn 1) y ∧
      ∀ K : AdmissibleSqIndex, serreCartanBasis.repr y K ≠ 0 →
        natExcess 2 K.1 < natExcess 2 ((2 ^ (n + 1) + 1) :: L) := by
  obtain ⟨y, hy_mem, hy_eq⟩ := lemma_stringk_graded hJ
  have hstrict : ∀ K : AdmissibleSqIndex, serreCartanBasis.repr y K ≠ 0 →
      natExcess 2 K.1 ≤ natExcess 2 ((2 ^ (n + 1) + 1) :: L) - 2 ∧
        natExcess 2 K.1 < natExcess 2 ((2 ^ (n + 1) + 1) :: L) := fun K hK ↦
    natExcess_le_sub_two_of_headLe hJ
      ((mem_steenrodDegSubmodule_iff.mp hy_mem.1) K hK)
      ((mem_steenrodHeadLeSubmodule_iff.mp hy_mem.2) K hK)
  have hex : y ∈ excessLe (natExcess 2 ((2 ^ (n + 1) + 1) :: L) - 2) :=
    mem_steenrodExcessLeSubmodule_iff.mpr fun K hK ↦ (hstrict K hK).1
  exact ⟨y, ⟨hy_mem, hex⟩, hy_eq, fun K hK ↦ (hstrict K hK).2⟩

/-- **Lemma `excess`**: for admissible `J = (2 ^ (n + 1) + 1) :: L`, `2 ≤ natExcess 2 J` and
`[Sq^J] ∈ excessLeIn (steenrodSubalgAn 1) (natExcess 2 J - 2)` in $\mathcal{A}//\mathcal{A}_1$. -/
theorem lemma_excess {n : ℕ} {L : List ℕ}
    (hJ : IsAdmissibleMultiIndex 2 ((2 ^ (n + 1) + 1) :: L)) :
    2 ≤ natExcess 2 ((2 ^ (n + 1) + 1) :: L) ∧
      steenrodHopfQuotMap (steenrodSubalgAn 1) (steenrodWord ((2 ^ (n + 1) + 1) :: L)) ∈
        excessLeIn (steenrodSubalgAn 1) (natExcess 2 ((2 ^ (n + 1) + 1) :: L) - 2) := by
  obtain ⟨y, hy_mem, hy_eq, _⟩ := lemma_excess_graded hJ
  exact ⟨two_le_natExcess_of_admissible_two_pow_add_one hJ,
    hy_eq ▸ steenrodHopfQuotMap_mem_excessLeIn hy_mem.2⟩

end Papers.arxiv_2401_06615
