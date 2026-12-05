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

public import Papers.arxiv_2401_06615.ThomOrder

import Mathlib.Data.Nat.Choose.Lucas

/-!
# Steenrod Algebra Filtration Bounds (`basic` and `An`)

Formalizes Propositions `basic` and `An` of Donald M. Davis and W. Stephen Wilson,
*The cohomology of the connective spectra for K-theory revisited* (`arXiv:2401.06615`):

1. **Proposition `basic`**: `Sq^a T_b ⊆ T_{basicBound a b}`, proved in both degree-graded and
   ungraded forms via the Thom module $H^*(MO)$, Wu's formula, and Thom's monomial order
   `thomMonoLT`, together with the three explicit case corollaries, the uniform `T_{a + b}` bound,
   and sharpness in both the `b ≤ a < 2 * b` and `0 < a < b` regimes.
2. **Proposition `An`**: in $\mathcal{A}//\mathcal{A}_n$, if $\alpha(m) \le n$, then
   $\mathrm{Sq}^{m+1} \in T_m$, proved in graded and ungraded forms by strong induction on `m` via
   the binary carry split $m = 2a + b$ with `a &&& b = 0`, `Nat.odd_choose_add_iff_land_eq_zero`,
   Proposition `basic`, and the Adem relation for $\mathrm{Sq}^a \mathrm{Sq}^{a + b + 1}$.

Verified under standard Lean axioms.

## Main declarations

- `basicBound`, `basicBound_def`, `basicBound_of_two_mul_le`, `basicBound_of_le_of_lt`,
  `basicBound_of_lt`, `basicBound_le_add`.
- `vars_le_add_of_symmSteenrodSq`, `vars_le_basicBound_of_thomSq`.
- `proposition_basic_graded`, `proposition_basic`, `proposition_basic_ge`,
  `proposition_basic_mid`, `proposition_basic_lt`, `proposition_basic_general`.
- `proposition_basic_sharp_mid`, `proposition_basic_sharp_one`, `proposition_basic_sharp_lt`.
- `proposition_An_graded`, `proposition_An`.

## Source correspondence

`final.tex` (`arXiv:2401.06615`, NYJM 30 (2024), 513–520):
- Proposition `\label{basic}` (`final.tex:366-383`, proof `final.tex:469-495`, remark
  `final.tex:385-386`): `basicBound`, `proposition_basic_graded`, `proposition_basic`,
  `proposition_basic_ge`, `proposition_basic_mid`, `proposition_basic_lt`,
  `proposition_basic_general`, `proposition_basic_sharp_mid`, `proposition_basic_sharp_one`,
  `proposition_basic_sharp_lt`.
- Proposition `\label{An}` (`final.tex:411-414`, proof `final.tex:511-535`):
  `proposition_An_graded`, `proposition_An`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2401_06615

open AlgebraicTopology PaperLib.AlgebraicTopology MvPolynomial DirectSum
open scoped AlgebraicTopology

/-! ### Head-Filtration Bound `basicBound` -/

/-- Upper head bound in Proposition `basic`: `a` when `2 * b ≤ a`, `2 * b - 1` when
`b ≤ a < 2 * b`, and `a + b` when `a < b`. -/
def basicBound (a b : ℕ) : ℕ :=
  if 2 * b ≤ a then a else if b ≤ a then 2 * b - 1 else a + b

/-- Definitional unfolding of `basicBound`. -/
lemma basicBound_def (a b : ℕ) :
    basicBound a b = if 2 * b ≤ a then a else if b ≤ a then 2 * b - 1 else a + b := by
  rw [basicBound]

/-- Evaluation of `basicBound a b` in the admissible regime `2 * b ≤ a`. -/
theorem basicBound_of_two_mul_le {a b : ℕ} (hab : 2 * b ≤ a) : basicBound a b = a := by
  rw [basicBound_def, ite_eq_left_iff.mpr fun h ↦ absurd hab h]

/-- Evaluation of `basicBound a b` in the middle regime `b ≤ a < 2 * b`. -/
theorem basicBound_of_le_of_lt {a b : ℕ} (hba : b ≤ a) (hab : a < 2 * b) :
    basicBound a b = 2 * b - 1 := by
  rw [basicBound_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_left_iff.mpr fun h ↦ absurd hba h]

/-- Evaluation of `basicBound a b` in the small regime `a < b`. -/
theorem basicBound_of_lt {a b : ℕ} (hab : a < b) : basicBound a b = a + b := by
  rw [basicBound_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Uniform upper bound `basicBound a b ≤ a + b`. -/
theorem basicBound_le_add (a b : ℕ) : basicBound a b ≤ a + b := by
  rw [basicBound_def]
  split_ifs <;> omega

private lemma a_le_basicBound (a b : ℕ) : a ≤ basicBound a b := by
  rw [basicBound_def]
  split_ifs <;> omega

/-! ### Variable Bounds on Symmetric Functions and the Thom Module -/

private lemma vars_le_of_symmW' (m : ℕ) :
    ∀ μ ∈ (symmToMv (symmW m)).support, ∀ r, μ r ≠ 0 → r + 1 ≤ m := by
  intro μ hμ r hr
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [symmW_zero, map_one, MvPolynomial.support_one, Finset.mem_singleton] at hμ
    subst hμ; exact absurd rfl hr
  · rw [symmToMv_symmW_of_pos hm, MvPolynomial.support_X, Finset.mem_singleton] at hμ
    subst hμ; rw [Finsupp.single_apply] at hr
    split_ifs at hr with h <;> [omega; exact absurd rfl hr]

private lemma vars_pred_of_mul' {P : ℕ → Prop} {f g : TauCeti.SymmetricFunction (ZMod 2)}
    (hf : ∀ μ ∈ (symmToMv f).support, ∀ r, μ r ≠ 0 → P r)
    (hg : ∀ μ ∈ (symmToMv g).support, ∀ r, μ r ≠ 0 → P r) :
    ∀ μ ∈ (symmToMv (f * g)).support, ∀ r, μ r ≠ 0 → P r := by
  classical
  intro μ hμ r hr; rw [map_mul] at hμ
  obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hμ)
  rw [Finsupp.coe_add, Pi.add_apply] at hr
  exact if hr₁ : μ₁ r = 0 then hg μ₂ hμ₂ r (by rwa [hr₁, zero_add] at hr) else hf μ₁ hμ₁ r hr₁

private lemma vars_pred_of_sum' {ι : Type*} {P : ℕ → Prop} (s : Finset ι)
    (f : ι → TauCeti.SymmetricFunction (ZMod 2))
    (hf : ∀ i ∈ s, ∀ μ ∈ (symmToMv (f i)).support, ∀ r, μ r ≠ 0 → P r) :
    ∀ μ ∈ (symmToMv (∑ i ∈ s, f i)).support, ∀ r, μ r ≠ 0 → P r := by
  classical
  intro μ hμ r hr; rw [map_sum] at hμ
  obtain ⟨i, hi, hμi⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hμ)
  exact hf i hi μ hμi r hr

private lemma symmSteenrodSq_one_eq' (a : ℕ) :
    symmSteenrodSq a (1 : TauCeti.SymmetricFunction (ZMod 2)) = if a = 0 then 1 else 0 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  · rw [← symmW_zero, symmSteenrodSq_symmW_gt ha, ite_eq_right_iff.mpr fun h ↦ absurd h ha.ne']

private lemma symm_as_sum_monomial' (f : TauCeti.SymmetricFunction (ZMod 2)) :
    f = ∑ μ ∈ (symmToMv f).support,
      (symmToMv f).coeff μ • symmToMv.symm (MvPolynomial.monomial μ 1) := by
  apply symmToMv.injective; rw [map_sum]
  conv_lhs => rw [MvPolynomial.as_sum (p := symmToMv f)]
  exact Finset.sum_congr rfl fun μ _ ↦ by
    rw [map_smul, AlgEquiv.apply_symm_apply, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

private lemma symmToMv_symm_monomial_eq_prod' (μ : ℕ →₀ ℕ) :
    symmToMv.symm (MvPolynomial.monomial μ 1) = μ.prod fun r k ↦ symmW (r + 1) ^ k := by
  rw [MvPolynomial.monic_monomial_eq, map_finsuppProd]
  exact Finset.prod_congr rfl fun r _ ↦ by dsimp only; rw [map_pow, symmToMv_symm_X]

private lemma vars_le_add_of_symmSteenrodSq_symmW {a j : ℕ} (hj : 1 ≤ j) :
    ∀ μ ∈ (symmToMv (symmSteenrodSq a (symmW j))).support, ∀ r, μ r ≠ 0 → r + 1 ≤ j + a := by
  have hW : ∀ m ≤ j + a, ∀ μ ∈ (symmToMv (symmW m)).support, ∀ r, μ r ≠ 0 → r + 1 ≤ j + a :=
    fun m hm μ hμ r hr ↦ le_trans (vars_le_of_symmW' m μ hμ r hr) hm
  rcases lt_trichotomy a j with hlt | rfl | hgt
  · rw [symmSteenrodSq_symmW hj (le_of_lt hlt)]
    refine vars_pred_of_sum' _ _ fun t ht μ hμ r hr ↦ ?_
    have hta : t ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    rw [map_smul] at hμ
    exact vars_pred_of_mul' (hW (a - t) (by omega)) (hW (j + t) (by omega))
      μ (MvPolynomial.support_smul hμ) r hr
  · rw [symmSteenrodSq_symmW_self]
    exact vars_pred_of_mul' (hW a (by omega)) (hW a (by omega))
  · rw [symmSteenrodSq_symmW_gt hgt, map_zero, MvPolynomial.support_zero]
    intro μ hμ; simp at hμ

/-- If every variable `r` of `f` satisfies `r + 1 ≤ M`, then every variable `r` of
`symmSteenrodSq t f` satisfies `r + 1 ≤ M + t`. -/
theorem vars_le_add_of_symmSteenrodSq {M : ℕ} (t : ℕ)
    {f : TauCeti.SymmetricFunction (ZMod 2)}
    (hf : ∀ μ ∈ (symmToMv f).support, ∀ r, μ r ≠ 0 → r + 1 ≤ M) :
    ∀ μ ∈ (symmToMv (symmSteenrodSq t f)).support, ∀ r, μ r ≠ 0 → r + 1 ≤ M + t := by
  let P : TauCeti.SymmetricFunction (ZMod 2) → Prop := fun g ↦
    ∀ a : ℕ, ∀ μ ∈ (symmToMv (symmSteenrodSq a g)).support, ∀ r, μ r ≠ 0 → r + 1 ≤ M + a
  have h1 : P 1 := fun a μ hμ r hr ↦ by
    rw [symmSteenrodSq_one_eq'] at hμ
    split_ifs at hμ
    · rw [map_one, MvPolynomial.support_one, Finset.mem_singleton] at hμ
      subst hμ; exact absurd rfl hr
    · rw [map_zero, MvPolynomial.support_zero] at hμ; simp at hμ
  have hmul : ∀ x y, P x → P y → P (x * y) := fun x y hx hy a ↦ by
    rw [symmSteenrodSq_mul]
    refine vars_pred_of_sum' _ _ fun i hi ↦ ?_
    have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact vars_pred_of_mul'
      (fun μ₁ hμ₁ r hr ↦ le_trans (hx i μ₁ hμ₁ r hr) (by omega))
      (fun μ₂ hμ₂ r hr ↦ le_trans (hy (a - i) μ₂ hμ₂ r hr) (by omega))
  have hmon : ∀ μ : ℕ →₀ ℕ, (∀ r, μ r ≠ 0 → r + 1 ≤ M) →
      P (symmToMv.symm (MvPolynomial.monomial μ 1)) := fun μ hμ ↦ by
    rw [symmToMv_symm_monomial_eq_prod', Finsupp.prod]
    refine Finset.prod_induction _ P hmul h1 fun s hs ↦ ?_
    have hs_le : P (symmW (s + 1)) := fun a ν hν r hr ↦
      le_trans (vars_le_add_of_symmSteenrodSq_symmW (Nat.succ_pos s) ν hν r hr)
        (Nat.add_le_add_right (hμ s (Finsupp.mem_support_iff.mp hs)) a)
    induction μ s with
    | zero => simpa only [pow_zero] using h1
    | succ k ih => simpa only [pow_succ] using hmul _ _ ih hs_le
  rw [symm_as_sum_monomial' f, map_sum]
  refine vars_pred_of_sum' _ _ fun ν hν μ hμ r hr ↦ ?_
  rw [map_smul, map_smul] at hμ
  exact hmon ν (hf ν hν) t μ (MvPolynomial.support_smul hμ) r hr

private lemma vars_le_of_thomWord_thomClass {b : ℕ} {I : AdmissibleSqIndex}
    (hI : ∀ i ∈ I.1.head?, i ≤ b) :
    ∀ μ ∈ (symmToMv (thomWord I.1 thomClass).toSymm).support, ∀ r, μ r ≠ 0 → r + 1 ≤ b := by
  obtain ⟨L, hL⟩ := I
  rcases L with _ | ⟨i₁, I'⟩
  · intro μ hμ r hr
    rw [thomWord_nil, toSymm_thomClass, map_one, MvPolynomial.support_one,
      Finset.mem_singleton] at hμ
    subst hμ
    exact absurd rfl hr
  · have hi₁ : i₁ ≤ b := hI i₁ rfl
    intro μ hμ r hr
    exact le_trans (vars_le_head_of_thomWord_thomClass hL μ hμ r hr) hi₁

private lemma toSymm_sum {ι : Type*} (s : Finset ι) (g : ι → SymmetricThom) :
    (∑ i ∈ s, g i).toSymm = ∑ i ∈ s, (g i).toSymm := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x s' hx ih => simp [Finset.sum_insert hx, ih]

/-- Variable bound for `thomSq a (thomWord I.1 thomClass)` when the head of `I` is `≤ b`:
every appearing variable `r` satisfies `r + 1 ≤ basicBound a b`. -/
theorem vars_le_basicBound_of_thomSq (a b : ℕ) {I : AdmissibleSqIndex}
    (hI : ∀ i ∈ I.1.head?, i ≤ b) :
    ∀ μ ∈ (symmToMv (thomSq a (thomWord I.1 thomClass)).toSymm).support,
      ∀ r, μ r ≠ 0 → r + 1 ≤ basicBound a b := by
  classical
  let f : TauCeti.SymmetricFunction (ZMod 2) := (thomWord I.1 thomClass).toSymm
  have hf : ∀ μ ∈ (symmToMv f).support, ∀ r, μ r ≠ 0 → r + 1 ≤ b :=
    vars_le_of_thomWord_thomClass hI
  have hthom : thomWord I.1 thomClass = thomMul f thomClass :=
    SymmetricThom.ext (by rw [toSymm_thomMul, toSymm_thomClass, mul_one])
  have hsymm : (thomSq a (thomWord I.1 thomClass)).toSymm =
      ∑ i ∈ Finset.range (a + 1), symmW (a - i) * symmSteenrodSq i f := by
    conv_lhs => rw [hthom, thomSq_thomMul_thomClass, toSymm_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [toSymm_thomMul, toSymm_thomClass, mul_one]
  rw [hsymm]
  refine vars_pred_of_sum' _ _ fun i hi ↦ ?_
  have hia : i ≤ a := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  refine vars_pred_of_mul'
    (fun μ₁ hμ₁ r hr ↦
      le_trans (vars_le_of_symmW' (a - i) μ₁ hμ₁ r hr)
        (le_trans (Nat.sub_le a i) (a_le_basicBound a b)))
    (fun μ₂ hμ₂ r hr ↦ ?_)
  have hlt2b := vars_lt_two_mul_of_symmSteenrodSq i hf μ₂ hμ₂ r hr
  have hadd := vars_le_add_of_symmSteenrodSq i hf μ₂ hμ₂ r hr
  rw [basicBound_def]
  split_ifs <;> omega

/-! ### Proposition `basic` -/

private lemma wordMonom_ne_zero_mem' : ∀ L : List ℕ, ∀ {r : ℕ}, wordMonom L r ≠ 0 → r + 1 ∈ L
  | [], _, hr => by simp at hr
  | x :: L', r, hr => by
    rw [wordMonom_cons, Finsupp.coe_add, Pi.add_apply] at hr
    split_ifs at hr with hx
    · rw [Finsupp.single_apply] at hr
      split_ifs at hr with hrx
      · subst hrx
        rw [Nat.sub_add_cancel hx]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (wordMonom_ne_zero_mem' L' (by rwa [zero_add] at hr))
    · exact List.mem_cons_of_mem x
        (wordMonom_ne_zero_mem' L' (by rwa [Finsupp.coe_zero, Pi.zero_apply, zero_add] at hr))

private lemma mem_le_head_of_admissible :
    ∀ {k : ℕ} {L' : List ℕ}, IsAdmissibleMultiIndex 2 (k :: L') → ∀ x ∈ k :: L', x ≤ k
  | k, [], _, x, hx => by simp only [List.mem_singleton] at hx; omega
  | k, k₂ :: L'', hL, x, hx => by
    obtain ⟨_, _, hstep, hadm⟩ := (isAdmissibleMultiIndex_cons_cons_iff 2 k k₂ L'').mp hL
    have h2 : 2 * k₂ ≤ k := (isAdmissibleStep_iff 2 k k₂).mp hstep
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact le_rfl
    · exact le_trans (mem_le_head_of_admissible hadm x hx') (by omega)

private lemma wordMonom_vars_le_of_headLe {M : ℕ} {I : AdmissibleSqIndex}
    (hI : ∀ i ∈ I.1.head?, i ≤ M) : ∀ r, wordMonom I.1 r ≠ 0 → r < M := by
  obtain ⟨L, hL⟩ := I
  rcases L with _ | ⟨k, L'⟩
  · intro r hr; simp at hr
  · intro r hr
    have hk : k ≤ M := hI k rfl
    have hmem : r + 1 ∈ k :: L' := wordMonom_ne_zero_mem' (k :: L') hr
    have hle : r + 1 ≤ k := mem_le_head_of_admissible hL (r + 1) hmem
    omega

private lemma serreCartan_repr_sum (θ : ModTwoSteenrodAlgebra) :
    θ = ∑ I ∈ (serreCartanBasis.repr θ).support,
      (serreCartanBasis.repr θ I) • steenrodWord I.1 := by
  have h := serreCartanBasis.linearCombination_repr θ
  rw [Finsupp.linearCombination_apply] at h
  simpa only [Finsupp.sum, serreCartanBasis_apply] using h.symm

/-- Graded form of **Proposition `basic`**: if `θ` is homogeneous of degree `d` and lies in
`headLe b`, then `steenrodSqGen a * θ` is homogeneous of degree `a + d` and lies in
`headLe (basicBound a b)`. -/
theorem proposition_basic_graded {a b d : ℕ} {θ : ModTwoSteenrodAlgebra}
    (hθ : θ ∈ steenrodDegSubmodule d ⊓ headLe b) :
    steenrodSqGen a * θ ∈ steenrodDegSubmodule (a + d) ⊓ headLe (basicBound a b) := by
  classical
  have ha_deg : steenrodSqGen a ∈ steenrodDegSubmodule a := by
    rw [← steenrodWord_singleton, ← show multiIndexDegree [a] = a from by simp]
    exact steenrodWord_mem_steenrodDegSubmodule [a]
  have hψ_deg : steenrodSqGen a * θ ∈ steenrodDegSubmodule (a + d) :=
    mul_mem_steenrodDegSubmodule ha_deg hθ.1
  refine ⟨hψ_deg, ?_⟩
  let ψ : ModTwoSteenrodAlgebra := steenrodSqGen a * θ
  change ψ ∈ steenrodHeadLeSubmodule (basicBound a b)
  rw [mem_steenrodHeadLeSubmodule_iff]
  by_contra hnot
  push Not at hnot
  obtain ⟨Jbad, hJbad_nz, jbad, hjbad_mem, hjbad_gt⟩ := hnot
  let S : Finset AdmissibleSqIndex :=
    (serreCartanBasis.repr ψ).support.filter fun J ↦ ∃ j ∈ J.1.head?, basicBound a b < j
  have hS : S.Nonempty :=
    ⟨Jbad, Finset.mem_filter.mpr
      ⟨Finsupp.mem_support_iff.mpr hJbad_nz, jbad, hjbad_mem, hjbad_gt⟩⟩
  let M : Finset (ℕ →₀ ℕ) := S.image fun K ↦ wordMonom K.1
  obtain ⟨μ₀, hμ₀M, hμ₀max⟩ := exists_max_thomMonoLT M (hS.image _)
  obtain ⟨J₀, hJ₀S, hJ₀μ⟩ := Finset.mem_image.mp hμ₀M
  have hJ₀_supp : J₀ ∈ (serreCartanBasis.repr ψ).support := (Finset.mem_filter.mp hJ₀S).1
  obtain ⟨j₀, hj₀_head, hj₀_gt⟩ := (Finset.mem_filter.mp hJ₀S).2
  have hj₀_pos : 0 < j₀ := by omega
  have hJ₀_cons : ∃ J₀', J₀.1 = j₀ :: J₀' := by
    rcases h : J₀.1 with _ | ⟨x, xs⟩
    · simp [h] at hj₀_head
    · simp only [h, List.head?_cons, Option.mem_def, Option.some.injEq] at hj₀_head
      exact ⟨xs, hj₀_head ▸ rfl⟩
  obtain ⟨J₀', hJ₀'⟩ := hJ₀_cons
  have hμ₀_nz : μ₀ (j₀ - 1) ≠ 0 := by
    rw [← hJ₀μ, hJ₀', wordMonom_cons_of_pos hj₀_pos]
    simp
  have hvars_ψ : ∀ μ ∈ (symmToMv (thomModTwoSteenrodHom ψ thomClass).toSymm).support,
      ∀ r, μ r ≠ 0 → r + 1 ≤ basicBound a b := by
    have hψ_thom : thomModTwoSteenrodHom ψ thomClass =
        ∑ I ∈ (serreCartanBasis.repr θ).support,
          (serreCartanBasis.repr θ I) • thomSq a (thomWord I.1 thomClass) := by
      dsimp only [ψ]
      conv_lhs =>
        rw [serreCartan_repr_sum θ, map_mul, mul_apply_eq_comp, thomModTwoSteenrodHom_sqGen,
          map_sum, LinearMap.sum_apply, map_sum]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [map_smul, LinearMap.smul_apply, map_smul, thomWord_def]
    rw [hψ_thom, toSymm_sum]
    refine vars_pred_of_sum' _ _ fun I hI μ hμ r hr ↦ ?_
    rw [toSymm_smul, map_smul] at hμ
    have hIhead := mem_steenrodHeadLeSubmodule_iff.mp hθ.2 I (Finsupp.mem_support_iff.mp hI)
    exact vars_le_basicBound_of_thomSq a b hIhead μ (MvPolynomial.support_smul hμ) r hr
  have hcoeff_zero : (symmToMv (thomModTwoSteenrodHom ψ thomClass).toSymm).coeff μ₀ = 0 := by
    rw [← MvPolynomial.notMem_support_iff]
    intro hmem
    have hle := hvars_ψ μ₀ hmem (j₀ - 1) hμ₀_nz
    omega
  have hcoeff_one : (symmToMv (thomModTwoSteenrodHom ψ thomClass).toSymm).coeff μ₀ =
      serreCartanBasis.repr ψ J₀ := by
    conv_lhs =>
      rw [serreCartan_repr_sum ψ, map_sum, LinearMap.sum_apply, toSymm_sum, map_sum,
        MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single J₀]
    · simp only [map_smul, LinearMap.smul_apply, toSymm_smul, MvPolynomial.coeff_smul,
        smul_eq_mul]
      rw [← thomWord_def, ← hJ₀μ, coeff_wordMonom_thomWord_thomClass, mul_one]
    · intro K hK hKJ₀
      simp only [map_smul, LinearMap.smul_apply, toSymm_smul, MvPolynomial.coeff_smul,
        smul_eq_mul]
      have hlt : thomMonoLT (wordMonom K.1) μ₀ := by
        by_cases hKS : K ∈ S
        · have hne : wordMonom K.1 ≠ μ₀ := fun hEq ↦
            hKJ₀ (wordMonom_injective_of_admissible (hEq.trans hJ₀μ.symm))
          exact hμ₀max (wordMonom K.1) (Finset.mem_image_of_mem _ hKS) hne
        · have hKhead : ∀ k ∈ K.1.head?, k ≤ basicBound a b := fun k hk ↦ by_contra fun hgt ↦
            hKS (Finset.mem_filter.mpr ⟨hK, k, hk, Nat.lt_of_not_ge hgt⟩)
          have hKdeg := (mem_steenrodDegSubmodule_iff.mp hψ_deg) K (Finsupp.mem_support_iff.mp hK)
          have hJ₀deg :=
            (mem_steenrodDegSubmodule_iff.mp hψ_deg) J₀ (Finsupp.mem_support_iff.mp hJ₀_supp)
          have hw : thomWeight (wordMonom K.1) = thomWeight μ₀ := by
            rw [← hJ₀μ, thomWeight_wordMonom, thomWeight_wordMonom, hKdeg, hJ₀deg]
          exact thomMonoLT_of_weight_eq_of_vars_lt hw
            (wordMonom_vars_le_of_headLe hKhead) ⟨j₀ - 1, by omega, hμ₀_nz⟩
      rw [← thomWord_def, coeff_eq_zero_of_thomMonoLT K hlt, mul_zero]
    · intro hnotmem
      exact (hnotmem hJ₀_supp).elim
  rw [hcoeff_zero] at hcoeff_one
  exact (Finsupp.mem_support_iff.mp hJ₀_supp) hcoeff_one.symm

/-- **Proposition `basic`**: for every `θ ∈ headLe b`, `steenrodSqGen a * θ ∈ headLe
(basicBound a b)`. -/
theorem proposition_basic {a b : ℕ} {θ : ModTwoSteenrodAlgebra} (hθ : θ ∈ headLe b) :
    steenrodSqGen a * θ ∈ headLe (basicBound a b) := by
  nth_rw 1 [serreCartan_repr_sum θ]
  rw [Finset.mul_sum]
  refine Submodule.sum_mem _ fun I hI ↦ ?_
  rw [mul_smul_comm]
  refine Submodule.smul_mem _ _ ?_
  have hI_deg : steenrodWord I.1 ∈ steenrodDegSubmodule (multiIndexDegree I.1) :=
    steenrodWord_mem_steenrodDegSubmodule I.1
  have hI_head : steenrodWord I.1 ∈ headLe b :=
    steenrodWord_mem_steenrodHeadLeSubmodule I.2
      (mem_steenrodHeadLeSubmodule_iff.mp hθ I (Finsupp.mem_support_iff.mp hI))
  exact (proposition_basic_graded (a := a) ⟨hI_deg, hI_head⟩).2

/-- Case `2 * b ≤ a` of Proposition `basic`: `steenrodSqGen a * θ ∈ headLe a`. -/
theorem proposition_basic_ge {a b : ℕ} (hab : 2 * b ≤ a) {θ : ModTwoSteenrodAlgebra}
    (hθ : θ ∈ headLe b) : steenrodSqGen a * θ ∈ headLe a := by
  simpa only [basicBound_of_two_mul_le hab] using proposition_basic (a := a) hθ

/-- Case `b ≤ a < 2 * b` of Proposition `basic`: `steenrodSqGen a * θ ∈ headLe (2 * b - 1)`. -/
theorem proposition_basic_mid {a b : ℕ} (hba : b ≤ a) (hab : a < 2 * b)
    {θ : ModTwoSteenrodAlgebra} (hθ : θ ∈ headLe b) :
    steenrodSqGen a * θ ∈ headLe (2 * b - 1) := by
  simpa only [basicBound_of_le_of_lt hba hab] using proposition_basic (a := a) hθ

/-- Case `a < b` (generalizing `0 < a < b`) of Proposition `basic`:
`steenrodSqGen a * θ ∈ headLe (a + b)`. -/
theorem proposition_basic_lt {a b : ℕ} (hab : a < b) {θ : ModTwoSteenrodAlgebra}
    (hθ : θ ∈ headLe b) : steenrodSqGen a * θ ∈ headLe (a + b) := by
  simpa only [basicBound_of_lt hab] using proposition_basic (a := a) hθ

/-- Unconditional filtration bound (`final.tex:386`): `steenrodSqGen a * θ ∈ headLe (a + b)` for
all `a, b : ℕ` (including `a = 0`). -/
theorem proposition_basic_general (a b : ℕ) {θ : ModTwoSteenrodAlgebra} (hθ : θ ∈ headLe b) :
    steenrodSqGen a * θ ∈ headLe (a + b) :=
  steenrodHeadLeSubmodule_mono (basicBound_le_add a b) (proposition_basic (a := a) hθ)

/-! ### Sharpness of Proposition `basic` -/

private lemma natCast_zmod2_val_mul (c : ZMod 2) (x : ModTwoSteenrodAlgebra) :
    ((c.val : ℕ) : ModTwoSteenrodAlgebra) * x = c • x := by
  rw [← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul (ZMod 2), ZMod.natCast_zmod_val]

/-- Sharpness in the middle regime (`2 ≤ b`): `steenrodSqGen b * steenrodSqGen b ∉ headLe
(2 * b - 2)`, so `2 * b - 1` cannot be lowered in `proposition_basic_mid`. -/
theorem proposition_basic_sharp_mid {b : ℕ} (hb : 2 ≤ b) :
    steenrodSqGen b * steenrodSqGen b ∉ headLe (2 * b - 2) := by
  have had := satisfiesAdemRelations_steenrodSqGen.adem (a := b) (b := b) (by omega) (by omega)
  have hAdm1 : IsAdmissibleMultiIndex 2 [2 * b - 1, 1] :=
    (isAdmissibleMultiIndex_cons_cons_iff 2 (2 * b - 1) 1 []).mpr
      ⟨by omega, isAdmissibleMod_two _, (isAdmissibleStep_iff 2 _ _).mpr (by omega),
        (isAdmissibleMultiIndex_singleton_iff 2 1).mpr ⟨Nat.one_pos, isAdmissibleMod_two 1⟩⟩
  let J₁ : AdmissibleSqIndex := ⟨[2 * b - 1, 1], hAdm1⟩
  have hrepr : serreCartanBasis.repr (steenrodSqGen b * steenrodSqGen b) J₁ = 1 := by
    rw [had, map_sum]
    have hsum : ∀ c ∈ Finset.range (b / 2 + 1),
        serreCartanBasis.repr (((ademCoeff b b c).val : ModTwoSteenrodAlgebra) *
          (steenrodSqGen (b + b - c) * steenrodSqGen c)) J₁ =
        if c = 1 then 1 else 0 := by
      intro c hc
      have hcb : c ≤ b / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hc)
      rw [natCast_zmod2_val_mul, map_smul, Finsupp.smul_apply]
      rcases Nat.eq_zero_or_pos c with rfl | hcpos
      · rw [ademCoeff_def, mul_zero, Nat.sub_zero, Nat.sub_zero,
          Nat.choose_eq_zero_of_lt (by omega : b - 1 < b), Nat.cast_zero, zero_smul]
        simp
      · have hAdmC : IsAdmissibleMultiIndex 2 [b + b - c, c] :=
          (isAdmissibleMultiIndex_cons_cons_iff 2 (b + b - c) c []).mpr
            ⟨by omega, isAdmissibleMod_two _, (isAdmissibleStep_iff 2 _ _).mpr (by omega),
              (isAdmissibleMultiIndex_singleton_iff 2 c).mpr ⟨hcpos, isAdmissibleMod_two c⟩⟩
        let Jc : AdmissibleSqIndex := ⟨[b + b - c, c], hAdmC⟩
        have hword : steenrodSqGen (b + b - c) * steenrodSqGen c = serreCartanBasis Jc := by
          rw [serreCartanBasis_apply, steenrodWord_cons, steenrodWord_singleton]
        rw [hword, serreCartanBasis.repr_self, Finsupp.single_apply]
        by_cases hc1 : c = 1
        · subst hc1
          have hcoeff1 : ademCoeff b b 1 = 1 := by
            rw [ademCoeff_def, mul_one, show b - 1 - 1 = b - 2 by omega,
              show b - 2 = b - 2 from rfl, Nat.choose_self, Nat.cast_one]
          have hJJ : Jc = J₁ := Subtype.ext (by simp [Jc, J₁]; omega)
          simp [hcoeff1, hJJ]
        · have hne : Jc ≠ J₁ := fun h ↦ by
            have hval := congrArg (fun I : AdmissibleSqIndex ↦ I.1) h
            simp only [Jc, J₁, List.cons.injEq, and_true] at hval
            exact hc1 hval.2
          simp [hc1, hne]
    rw [Finsupp.finsetSum_apply, Finset.sum_congr rfl hsum, Finset.sum_ite_eq',
      ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h]
  intro hmem
  have hle := mem_steenrodHeadLeSubmodule_iff.mp hmem J₁ (by rw [hrepr]; decide) (2 * b - 1) rfl
  omega

/-- Sharpness in the middle regime for `b = 1, a = 1`: `1 ∈ headLe 1` and
`steenrodSqGen 1 * 1 ∉ headLe 0`. -/
theorem proposition_basic_sharp_one :
    (1 : ModTwoSteenrodAlgebra) ∈ headLe 1 ∧ steenrodSqGen 1 * 1 ∉ headLe 0 := by
  refine ⟨one_mem_headLe 1, fun hmem ↦ ?_⟩
  have hAdm : IsAdmissibleMultiIndex 2 [1] :=
    (isAdmissibleMultiIndex_singleton_iff 2 1).mpr ⟨Nat.one_pos, isAdmissibleMod_two 1⟩
  let J : AdmissibleSqIndex := ⟨[1], hAdm⟩
  have hrepr : serreCartanBasis.repr (steenrodSqGen 1 * 1) J = 1 := by
    rw [mul_one, ← steenrodWord_singleton, ← serreCartanBasis_apply J,
      serreCartanBasis.repr_self, Finsupp.single_eq_same]
  have hle := mem_steenrodHeadLeSubmodule_iff.mp hmem J (by rw [hrepr]; decide) 1 rfl
  omega

/-- Sharpness in the small regime (`0 < a < b`): `steenrodSqGen a * steenrodSqGen b ∈
headLe (a + b - 1)` if and only if `(b - 1).choose a` is even (`((b - 1).choose a : ZMod 2) = 0`).
-/
theorem proposition_basic_sharp_lt {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    steenrodSqGen a * steenrodSqGen b ∈ headLe (a + b - 1) ↔ Even ((b - 1).choose a) := by
  have had := satisfiesAdemRelations_steenrodSqGen.adem (a := a) (b := b) ha (by omega)
  let tail : ModTwoSteenrodAlgebra := ∑ c ∈ Finset.range (a / 2),
    ((ademCoeff a b (c + 1)).val : ModTwoSteenrodAlgebra) *
      (steenrodSqGen (a + b - (c + 1)) * steenrodSqGen (c + 1))
  have htail_mem : tail ∈ headLe (a + b - 1) := by
    refine Submodule.sum_mem _ fun c hc ↦ ?_
    have hca : c + 1 ≤ a / 2 := Finset.mem_range.mp hc
    rw [natCast_zmod2_val_mul]
    refine Submodule.smul_mem _ _ ?_
    have hAdm : IsAdmissibleMultiIndex 2 [a + b - (c + 1), c + 1] :=
      (isAdmissibleMultiIndex_cons_cons_iff 2 (a + b - (c + 1)) (c + 1) []).mpr
        ⟨by omega, isAdmissibleMod_two _, (isAdmissibleStep_iff 2 _ _).mpr (by omega),
          (isAdmissibleMultiIndex_singleton_iff 2 (c + 1)).mpr
            ⟨Nat.succ_pos c, isAdmissibleMod_two (c + 1)⟩⟩
    rw [← steenrodWord_singleton (c + 1), ← steenrodWord_cons]
    exact steenrodWord_mem_steenrodHeadLeSubmodule hAdm fun i hi ↦ by
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hi
      omega
  have hdecomp : steenrodSqGen a * steenrodSqGen b =
      (((b - 1).choose a : ZMod 2)) • steenrodWord [a + b] + tail := by
    rw [had, Finset.sum_range_succ', add_comm]
    congr 1
    simp only [natCast_zmod2_val_mul, mul_zero, Nat.sub_zero, steenrodSqGen_zero, mul_one,
      ademCoeff_def, ← steenrodWord_singleton (a + b)]
  have hiff_top : steenrodSqGen a * steenrodSqGen b ∈ headLe (a + b - 1) ↔
      (((b - 1).choose a : ZMod 2)) • steenrodWord [a + b] ∈ headLe (a + b - 1) := by
    rw [hdecomp]
    exact ⟨fun h ↦ by simpa only [add_sub_cancel_right] using Submodule.sub_mem _ h htail_mem,
      fun h ↦ Submodule.add_mem _ h htail_mem⟩
  rw [hiff_top]
  have hAdmTop : IsAdmissibleMultiIndex 2 [a + b] :=
    (isAdmissibleMultiIndex_singleton_iff 2 (a + b)).mpr
      ⟨by omega, isAdmissibleMod_two (a + b)⟩
  let Jtop : AdmissibleSqIndex := ⟨[a + b], hAdmTop⟩
  have hrepr : serreCartanBasis.repr
      ((((b - 1).choose a : ZMod 2)) • steenrodWord [a + b]) Jtop =
      ((b - 1).choose a : ZMod 2) := by
    rw [map_smul, Finsupp.smul_apply, ← serreCartanBasis_apply Jtop,
      serreCartanBasis.repr_self, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  have hzmod : ((b - 1).choose a : ZMod 2) = 0 ↔ Even ((b - 1).choose a) := by
    rw [ZMod.natCast_eq_zero_iff, even_iff_two_dvd]
  rw [← hzmod]
  refine ⟨fun hmem ↦ ?_, fun h0 ↦ by rw [h0, zero_smul]; exact Submodule.zero_mem _⟩
  by_contra hnz
  have hle := mem_steenrodHeadLeSubmodule_iff.mp hmem Jtop (by rw [hrepr]; exact hnz) (a + b) rfl
  omega

/-! ### Proposition `An` -/

private lemma exists_testBit_true_false_of_popcount_succ_ne_one {m : ℕ}
    (hpop : (m + 1).popcount ≠ 1) :
    ∃ d : ℕ, 1 ≤ d ∧ m.testBit d = true ∧ m.testBit (d - 1) = false := by
  have hex_false : ∃ j : ℕ, m.testBit j = false :=
    ⟨m, Nat.testBit_eq_false_of_lt Nat.lt_two_pow_self⟩
  let j₀ := Nat.find hex_false
  have hj₀_false : m.testBit j₀ = false := Nat.find_spec hex_false
  have hj₀_lt : ∀ i < j₀, m.testBit i = true := fun i hi ↦
    Bool.eq_true_of_not_eq_false (Nat.find_min hex_false hi)
  have hex_true : ∃ d : ℕ, j₀ ≤ d ∧ m.testBit d = true := by
    by_contra hno
    push Not at hno
    have hm_eq : m = 2 ^ j₀ - 1 := by
      refine Nat.eq_of_testBit_eq fun i ↦ ?_
      rw [Nat.testBit_two_pow_sub_one]
      rcases lt_or_ge i j₀ with hij | hij
      · simp [hij, hj₀_lt i hij]
      · have : m.testBit i = false := Bool.eq_false_iff.mpr (hno i hij)
        simp [this, Nat.not_lt_of_ge hij]
    have hm1 : m + 1 = 2 ^ j₀ := by
      have hp := Nat.one_le_two_pow (n := j₀)
      omega
    exact hpop (hm1 ▸ Nat.popcount_two_pow j₀)
  let d := Nat.find hex_true
  have hd_spec : j₀ ≤ d ∧ m.testBit d = true := Nat.find_spec hex_true
  have hne : d ≠ j₀ := fun h ↦ by have ht := hd_spec.2; rw [h, hj₀_false] at ht; cases ht
  have hd1 : 1 ≤ d := by omega
  have hpred_false : m.testBit (d - 1) = false := by
    have hmin := Nat.find_min hex_true (show d - 1 < d by omega)
    rw [not_and] at hmin
    exact Bool.eq_false_iff.mpr (hmin (by omega))
  exact ⟨d, hd1, hd_spec.2, hpred_false⟩

private lemma testBit_mul_two_pow_eq (q k i : ℕ) :
    (q * 2 ^ k).testBit i = if i < k then false else q.testBit (i - k) := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  split_ifs with hik
  · have hdvd : 2 ^ (i + 1) ∣ q * 2 ^ k := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hik
      refine ⟨q * 2 ^ t, ?_⟩
      rw [show i.succ + t = i + 1 + t from rfl, pow_add, pow_add, pow_one]; ring
    have hdvd2 : 2 ∣ q * 2 ^ k / 2 ^ i := by
      obtain ⟨r, hr⟩ := hdvd
      rw [hr, pow_succ, mul_assoc, Nat.mul_div_cancel_left _ (Nat.two_pow_pos i)]
      exact dvd_mul_right 2 r
    simp [Nat.mod_eq_zero_of_dvd hdvd2]
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hik)
    rw [Nat.add_comm k t, pow_add, Nat.mul_div_mul_right _ _ (Nat.two_pow_pos k),
      Nat.add_sub_cancel]

private lemma binary_carry_split_props {m d : ℕ} (hd1 : 1 ≤ d)
    (hdt : m.testBit d = true) (hpf : m.testBit (d - 1) = false) :
    let a := (m / 2 ^ d) * 2 ^ (d - 1)
    let b := m % 2 ^ d
    0 < a ∧ m = 2 * a + b ∧ a &&& b = 0 ∧ (a + b).popcount = m.popcount := by
  intro a b
  have ha_pos : 0 < a := by
    refine Nat.mul_pos (Nat.pos_of_ne_zero fun hq0 ↦ ?_) (Nat.two_pow_pos (d - 1))
    have hf := Nat.testBit_eq_false_of_lt (Nat.lt_of_div_eq_zero (Nat.two_pow_pos d) hq0)
    rw [hdt] at hf; cases hf
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by
    obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd1
    rw [Nat.add_sub_cancel, pow_succ']
  have hm_eq : m = 2 * a + b := by
    have hdm := Nat.div_add_mod m (2 ^ d)
    dsimp only [a, b]
    calc
      m = 2 ^ d * (m / 2 ^ d) + m % 2 ^ d := hdm.symm
      _ = 2 * ((m / 2 ^ d) * 2 ^ (d - 1)) + m % 2 ^ d := by rw [hpow]; ring
  have hab : a &&& b = 0 := by
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.testBit_and, Nat.zero_testBit]
    rcases lt_trichotomy i (d - 1) with hlt | rfl | hgt
    · have ha_bit : a.testBit i = false := by
        dsimp only [a]; rw [testBit_mul_two_pow_eq, ite_eq_left_iff.mpr fun h ↦ absurd hlt h]
      simp [ha_bit]
    · have hb_bit : b.testBit (d - 1) = false := by
        dsimp only [b]
        rw [Nat.testBit_mod_two_pow, decide_eq_true (by omega : d - 1 < d), Bool.true_and, hpf]
      simp [hb_bit]
    · have hb_bit : b.testBit i = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Nat.mod_lt m (Nat.two_pow_pos d))
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))
      simp [hb_bit]
  have h2ab : (2 * a) &&& b = 0 := by
    refine Nat.eq_of_testBit_eq fun i ↦ ?_
    rw [Nat.testBit_and, Nat.zero_testBit]
    rcases lt_or_ge i d with hid | hid
    · have h2a : 2 * a = (m / 2 ^ d) * 2 ^ d := by dsimp only [a]; rw [hpow]; ring
      have hbit : (2 * a).testBit i = false := by
        rw [h2a, testBit_mul_two_pow_eq, ite_eq_left_iff.mpr fun h ↦ absurd hid h]
      simp [hbit]
    · have hb_bit : b.testBit i = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Nat.mod_lt m (Nat.two_pow_pos d))
          (Nat.pow_le_pow_right (by decide : 0 < 2) hid))
      simp [hb_bit]
  have hpop : (a + b).popcount = m.popcount := by
    rw [Nat.popcount_add_eq_iff_land_eq_zero.mpr hab, hm_eq,
      Nat.popcount_add_eq_iff_land_eq_zero.mpr h2ab, Nat.popcount_two_mul]
  exact ⟨ha_pos, hm_eq, hab, hpop⟩

/-- Graded form of **Proposition `An`**: if `m.popcount ≤ n`, then $\mathrm{Sq}^{m+1}$ is
congruent in $\mathcal{A}//\mathcal{A}_n$ to a homogeneous degree-`(m + 1)` element
`y ∈ headLe m`. -/
theorem proposition_An_graded (n m : ℕ) (hm : m.popcount ≤ n) :
    ∃ y ∈ steenrodDegSubmodule (m + 1) ⊓ headLe m,
      steenrodHopfQuotMap (steenrodSubalgAn n) (steenrodSqGen (m + 1)) =
        steenrodHopfQuotMap (steenrodSubalgAn n) y := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hpop1 : (m + 1).popcount = 1
    · obtain ⟨k, hk⟩ := Nat.popcount_eq_one_iff.mp hpop1
      have hmn : k ≤ n := by
        have hm_eq : m = 2 ^ k - 1 := by omega
        rwa [hm_eq, Nat.popcount_two_pow_sub_one] at hm
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [hk, steenrodHopfQuotMap_two_pow_eq_zero hmn, map_zero]
    · obtain ⟨d, hd1, hdt, hpf⟩ := exists_testBit_true_false_of_popcount_succ_ne_one hpop1
      obtain ⟨ha_pos, hm_eq, hab, hpop_ab⟩ := binary_carry_split_props hd1 hdt hpf
      set a := (m / 2 ^ d) * 2 ^ (d - 1)
      set b := m % 2 ^ d
      obtain ⟨Δ, hΔ_mem, hΔ_eq⟩ := ih (a + b) (by omega) (by rw [hpop_ab]; exact hm)
      have hbasic : steenrodSqGen a * Δ ∈ steenrodDegSubmodule (m + 1) ⊓ headLe m := by
        have hb := proposition_basic_graded (a := a) hΔ_mem
        have hdeg : a + (a + b + 1) = m + 1 := by omega
        have hbound : basicBound a (a + b) ≤ m := by rw [basicBound_def]; split_ifs <;> omega
        rw [hdeg] at hb
        exact ⟨hb.1, steenrodHeadLeSubmodule_mono hbound hb.2⟩
      have hadem := satisfiesAdemRelations_steenrodSqGen.adem
        (a := a) (b := a + b + 1) ha_pos (by omega)
      let tail : ModTwoSteenrodAlgebra := ∑ c ∈ Finset.range (a / 2),
        ((ademCoeff a (a + b + 1) (c + 1)).val : ModTwoSteenrodAlgebra) *
          (steenrodSqGen (a + (a + b + 1) - (c + 1)) * steenrodSqGen (c + 1))
      have htail_mem : tail ∈ steenrodDegSubmodule (m + 1) ⊓ headLe m := by
        refine Submodule.sum_mem _ fun c hc ↦ ?_
        have hca : c + 1 ≤ a / 2 := Finset.mem_range.mp hc
        rw [natCast_zmod2_val_mul]
        refine Submodule.smul_mem _ _ ?_
        have hAdm : IsAdmissibleMultiIndex 2 [a + (a + b + 1) - (c + 1), c + 1] :=
          (isAdmissibleMultiIndex_cons_cons_iff 2 (a + (a + b + 1) - (c + 1)) (c + 1) []).mpr
            ⟨by omega, isAdmissibleMod_two _, (isAdmissibleStep_iff 2 _ _).mpr (by omega),
              (isAdmissibleMultiIndex_singleton_iff 2 (c + 1)).mpr
                ⟨Nat.succ_pos c, isAdmissibleMod_two (c + 1)⟩⟩
        rw [← steenrodWord_singleton (c + 1), ← steenrodWord_cons]
        refine ⟨?_, steenrodWord_mem_steenrodHeadLeSubmodule hAdm fun i hi ↦ ?_⟩
        · have hdeg : multiIndexDegree [a + (a + b + 1) - (c + 1), c + 1] = m + 1 := by
            simp only [multiIndexDegree_cons, multiIndexDegree_nil, add_zero]; omega
          rw [← hdeg]; exact steenrodWord_mem_steenrodDegSubmodule _
        · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hi; omega
      have hcoeff0 : ademCoeff a (a + b + 1) 0 = 1 := by
        rw [ademCoeff_def, mul_zero, Nat.sub_zero, Nat.sub_zero, Nat.add_sub_cancel]
        exact ZMod.natCast_eq_one_iff_odd.mpr (Nat.odd_choose_add_iff_land_eq_zero.mpr hab)
      have hdecomp : steenrodSqGen a * steenrodSqGen (a + b + 1) =
          steenrodSqGen (m + 1) + tail := by
        rw [hadem, Finset.sum_range_succ', add_comm]
        congr 1
        simp only [natCast_zmod2_val_mul, hcoeff0, one_smul, Nat.sub_zero,
          steenrodSqGen_zero, mul_one, show a + (a + b + 1) = m + 1 by omega]
      have hq_eq : steenrodHopfQuotMap (steenrodSubalgAn n) (steenrodSqGen (m + 1) + tail) =
          steenrodHopfQuotMap (steenrodSubalgAn n) (steenrodSqGen a * Δ) := by
        rw [← hdecomp]
        change steenrodHopfQuotMap (steenrodSubalgAn n)
            (steenrodSqGen a • steenrodSqGen (a + b + 1)) =
          steenrodHopfQuotMap (steenrodSubalgAn n) (steenrodSqGen a • Δ)
        rw [LinearMap.map_smul, LinearMap.map_smul, hΔ_eq]
      refine ⟨steenrodSqGen a * Δ + tail, Submodule.add_mem _ hbasic htail_mem, ?_⟩
      rw [map_add] at hq_eq ⊢
      rw [← hq_eq, add_assoc, zmod2_add_self, add_zero]

/-- **Proposition `An`**: in $\mathcal{A}//\mathcal{A}_n$, if `m.popcount ≤ n`, then
`steenrodSqGen (m + 1)` lies in `headLeIn (steenrodSubalgAn n) m`. -/
theorem proposition_An (n m : ℕ) (hm : m.popcount ≤ n) :
    steenrodHopfQuotMap (steenrodSubalgAn n) (steenrodSqGen (m + 1)) ∈
      headLeIn (steenrodSubalgAn n) m := by
  obtain ⟨y, hy, heq⟩ := proposition_An_graded n m hm
  exact heq ▸ steenrodHopfQuotMap_mem_headLeIn hy.2

end Papers.arxiv_2401_06615
