module

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.GroupTheory.Perm.ViaEmbedding
public import Papers.arxiv_2412_12413.ParsevalCounting

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Senen-Cerda, "The suboptimality
   ratio of projective measurements restricted to low-rank subspaces", arXiv:2412.12413 (v1),
   https://arxiv.org/abs/2412.12413v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Large-$T$ Orbit-Weight Asymptotics for Parseval Frame Moments

Formalization in Lean with standard axioms of the uniform non-asymptotic bounds and large-$T$
asymptotic expansions for $|\Delta|(T) W_\Delta(T)$ and $|\Delta|(T) W_{d, \Delta}(T)$ from
Appendix A.4 (Lemma 16, and Lemma 17) of Albert Senen-Cerda, *"The suboptimality ratio of projective
measurements restricted to low-rank subspaces"*, `arXiv:2412.12413v1` (continuing
`Papers/arxiv_2412_12413/ParsevalOrbits.lean` and `Papers/arxiv_2412_12413/ParsevalCounting.lean`).

## Main declarations

- `Papers.arxiv_2412_12413.doubleOrbit_mul_diagCycleWeight_le`,
  `Papers.arxiv_2412_12413.doubleOrbit_mul_diagCycleWeight_sub_le`,
  `Papers.arxiv_2412_12413.doubleOrbit_mul_higherCycleWeight_le`: uniform non-asymptotic
  bounds for $|\Delta|(T) W_\Delta(T)$ and $|\Delta|(T) W_{d, \Delta}(T)$ for all $T \ge 2 k$.
- `Papers.arxiv_2412_12413.doubleOrbitCast_sound`,
  `Papers.arxiv_2412_12413.doubleOrbitCast`,
  `Papers.arxiv_2412_12413.doubleOrbitNumDistinct_doubleOrbitCast`,
  `Papers.arxiv_2412_12413.isBigO_doubleOrbit_mul_diagCycleWeight_sub`,
  `Papers.arxiv_2412_12413.isBigOWith_doubleOrbit_mul_higherCycleWeight`,
  `Papers.arxiv_2412_12413.isBigO_doubleOrbit_mul_higherCycleWeight`: canonical embedding of
  double orbits across $T_0 \le T$ and $T \to \infty$ asymptotic convergence and decay.
- `Papers.arxiv_2412_12413.counting_cycles_same_length`,
  `Papers.arxiv_2412_12413.sum_norm_counting_cycles_higher`,
  `Papers.arxiv_2412_12413.counting_cycles_higher`: diagonal cycle-factor polynomial
  summation identity and higher-order norm-sum and sum-norm polynomial upper bounds.

## Source correspondence

- Source TeX (`arXiv:2412.12413v1`),
  `Suboptimality-projective-measurements-restricted-low-rank-subspaces.tex`:
  - Appendix A.4 (`\label{secappendix:combinatorial}`, Lemma `\ref{lem:counting_cycles}`,
    Lemma `\ref{lem:asymptotic_bound_T}`): `doubleOrbit_mul_diagCycleWeight_le`,
    `doubleOrbit_mul_diagCycleWeight_sub_le`, `doubleOrbit_mul_higherCycleWeight_le`,
    `doubleOrbitCast`, `isBigO_doubleOrbit_mul_diagCycleWeight_sub`,
    `isBigOWith_doubleOrbit_mul_higherCycleWeight`, `isBigO_doubleOrbit_mul_higherCycleWeight`,
    `counting_cycles_same_length`, `sum_norm_counting_cycles_higher`, `counting_cycles_higher`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators Nat

namespace Papers.arxiv_2412_12413

open scoped Papers.arxiv_2412_12413

/-! ### Helper Bridges and Large-$T$ Orbit-Weight Asymptotics -/

section CycleCountingAsymptotics

private lemma permVertex_eq {T r : ℕ} (π : Equiv.Perm (Fin (T * r))) (t : Fin T) (q : Fin r) :
    permVertex π t q = π (cycleBlockEquiv T r (t, q)) := rfl

private lemma expIndexCard_eq {T k : ℕ} (ℓ : ExpIndex T k) :
    expIndexCard ℓ = (expIndexSupport ℓ).card := rfl

private lemma cycleFactor_numDistinct_eq {m k : ℕ} (V : CycleFactor m k) :
    V.numDistinct = V.support.card := rfl

private lemma cycleFactor_isDiagonal_iff {m k : ℕ} (V : CycleFactor m k) :
    V.isDiagonal ↔ ∀ e ∈ V.edges, e.1 = e.2 := Iff.rfl

private lemma cycleFactor_mult_eq {m k : ℕ} (V : CycleFactor m k) (i : Fin m) :
    V.mult i = (V.edges.filter (·.1 = i)).card := rfl

private lemma expIndexMult_eq {T k : ℕ} (ℓ : ExpIndex T k) (t : Fin T) :
    expIndexMult ℓ t = (Finset.univ.filter fun j : Fin k ↦ ℓ j = t).card := rfl

private lemma expFactorData_support_eq {T r k : ℕ} (Γ : ExpFactorData T r k) :
    Γ.support = expIndexSupport Γ.index := rfl

private lemma iterate_finNext_val_aux {k : ℕ} (n : ℕ) (j : Fin k) :
    (finNext^[n] j).1 = (j.1 + n) % k := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt j.2]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((finNext^[n] j).1 + 1) % k = (j.1 + (n + 1)) % k
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

private lemma exists_perm_eqOn {α : Type*} [Finite α]
    (S : Finset α) (f : α → α) (hf : Set.InjOn f S) :
    ∃ π : Equiv.Perm α, ∀ x ∈ S, π x = f x := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let complE : { x : α // x ∉ S } ≃ { y : α // y ∉ S.image f } := Fintype.equivOfCardEq
    (by simp only [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_image_of_injOn hf])
  let g : α → α := fun x ↦ if hx : x ∈ S then f x else (complE ⟨x, hx⟩).1
  have hbij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun x₁ x₂ h ↦ ?_, rfl⟩
    change (if hx : x₁ ∈ S then f x₁ else (complE ⟨x₁, hx⟩).1) =
      (if hx : x₂ ∈ S then f x₂ else (complE ⟨x₂, hx⟩).1) at h
    by_cases hx₁ : x₁ ∈ S <;> by_cases hx₂ : x₂ ∈ S
    · rw [dite_eq_left hx₁, dite_eq_left hx₂] at h; exact hf hx₁ hx₂ h
    · rw [dite_eq_left hx₁, dite_eq_right hx₂] at h
      exact absurd (h ▸ Finset.mem_image_of_mem f hx₁) (complE ⟨x₂, hx₂⟩).2
    · rw [dite_eq_right hx₁, dite_eq_left hx₂] at h
      exact absurd (h.symm ▸ Finset.mem_image_of_mem f hx₂) (complE ⟨x₁, hx₁⟩).2
    · rw [dite_eq_right hx₁, dite_eq_right hx₂] at h
      exact congrArg Subtype.val (complE.injective (Subtype.ext h))
  exact ⟨Equiv.ofBijective g hbij, fun x hx ↦
    (Equiv.ofBijective_apply g hbij x).trans (dite_eq_left hx)⟩

private lemma finset_sort_map_equiv {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∃ e : Fin s.card ≃ s,
      ∀ i : Fin s.card, f (e i).1 = ((s.val.map f).sort (· ≥ ·))[i.1]'(by simp) := by
  classical
  set L : List ℕ := (s.val.map f).sort (· ≥ ·)
  have hL_len : L.length = s.card := by simp [L]
  obtain ⟨l₀, hl₀⟩ := Quotient.exists_rep s.val
  have hl₀_nodup : l₀.Nodup := by
    have hs := s.nodup; rw [← hl₀] at hs; exact Multiset.coe_nodup.mp hs
  have hperm : List.Perm L (l₀.map f) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← hl₀]; rfl
  have hcomp : Relation.Comp (fun x1 x2 ↦ x1 = List.map f x2) List.Perm L l₀ :=
    (List.eq_map_comp_perm f).symm ▸ hperm
  obtain ⟨l₁, hl₁_map, hl₁_perm⟩ := hcomp
  have hl₁_nodup : l₁.Nodup := hl₁_perm.nodup_iff.mpr hl₀_nodup
  have hl₁_len : l₁.length = s.card := by rw [← List.length_map f, ← hl₁_map, hL_len]
  have hl₁_mem : ∀ x, x ∈ l₁ ↔ x ∈ s := fun x ↦ by
    rw [hl₁_perm.mem_iff, ← Finset.mem_val, ← hl₀]
    exact Multiset.mem_coe
  let g : Fin s.card → s := fun i ↦
    ⟨l₁[i.1]'(Nat.lt_of_lt_of_eq i.2 hl₁_len.symm), (hl₁_mem _).mp (List.getElem_mem _)⟩
  have hbij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun i₁ i₂ h ↦ ?_, by simp⟩
    exact Fin.ext (hl₁_nodup.getElem_inj_iff.mp (congrArg Subtype.val h))
  refine ⟨Equiv.ofBijective g hbij, fun i ↦ ?_⟩
  change f l₁[i.1] = L[i.1]
  calc f l₁[i.1] = (l₁.map f)[i.1]'(by simp [hl₁_len]) := (List.getElem_map f).symm
    _ = L[i.1] := by simp only [hl₁_map]

private lemma exists_multFrequencySupportEquiv {m k : ℕ} (κ : Fin m → ℕ)
    (hsum : ∑ i : Fin m, κ i = k) :
    ∃ e : { j : Fin k // 0 < (@multFrequency m k κ).val j } ≃ { i : Fin m // 0 < κ i },
      ∀ j, κ (e j).1 = (@multFrequency m k κ).val j.1 := by
  classical
  set S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 0 < κ i
  have hlist : ((Multiset.map κ S.val).sort (· ≥ ·)) = sortedPosList κ := by
    change ((Multiset.map κ (Finset.univ.filter fun i : Fin m ↦ 0 < κ i).val).sort (· ≥ ·)) =
      ((Finset.univ.val.map κ).filter (0 < ·)).sort (· ≥ ·)
    rw [Finset.filter_val, Multiset.filter_map]
    rfl
  have hcard : S.card = (sortedPosList κ).length := by
    rw [← hlist, Multiset.length_sort, Multiset.card_map, Finset.card_val]
  have hlen : S.card ≤ k := by
    calc S.card = ∑ _ ∈ S, 1 := by simp
      _ ≤ ∑ i ∈ S, κ i := Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i : Fin m, κ i := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      _ = k := hsum
  obtain ⟨eS, heS⟩ := finset_sort_map_equiv S κ
  let eJ : { j : Fin k // 0 < (@multFrequency m k κ).val j } ≃ Fin S.card :=
    { toFun := fun ⟨j, hj⟩ ↦ ⟨j.1, by
        rw [multFrequency_apply_of_sum_eq hsum] at hj
        by_contra hnot
        rw [List.getD_eq_default _ _ (by omega)] at hj
        omega⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨⟨i, lt_of_lt_of_le hi hlen⟩, by
        rw [multFrequency_apply_of_sum_eq hsum, List.getD_eq_getElem _ _ (hcard ▸ hi)]
        have hmem : (sortedPosList κ)[i]'(hcard ▸ hi) ∈ sortedPosList κ := List.getElem_mem _
        have hmem' : (sortedPosList κ)[i]'(hcard ▸ hi) ∈
            ((Finset.univ.val.map κ).filter (0 < ·)).sort (· ≥ ·) := hmem
        rw [Multiset.mem_sort, Multiset.mem_filter] at hmem'
        exact hmem'.2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ⟨(eJ.trans eS).trans (Equiv.subtypeEquivRight fun i ↦ by simp [S]), fun j ↦ ?_⟩
  change κ (eS (eJ j)).1 = (@multFrequency m k κ).val j.1
  rw [heS, multFrequency_apply_of_sum_eq hsum]
  have hlt : (eJ j).1 < (sortedPosList κ).length := hcard ▸ (eJ j).2
  change ((Multiset.map κ S.val).sort (· ≥ ·))[(eJ j).1] = (sortedPosList κ).getD (eJ j).1 0
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [hlist]

private lemma one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (ha0 : ∀ j ∈ s, 0 ≤ a j) (ha1 : ∀ j ∈ s, a j ≤ 1) :
    0 ≤ 1 - ∏ j ∈ s, a j ∧ 1 - ∏ j ∈ s, a j ≤ ∑ j ∈ s, (1 - a j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have ih' := ih (fun j hj ↦ ha0 j (Finset.mem_insert_of_mem hj))
      (fun j hj ↦ ha1 j (Finset.mem_insert_of_mem hj))
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x s)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x s)
    rw [Finset.prod_insert hx, Finset.sum_insert hx]
    exact ⟨by nlinarith, by nlinarith⟩

private lemma finset_prod_le_prod_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx]
    have hx0 : 0 ≤ f x := hf x (Finset.mem_insert_self x s)
    have hx_le : f x ≤ g x := hfg x (Finset.mem_insert_self x s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact mul_le_mul hx_le
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      hs0 (hx0.trans hx_le)

private lemma prod_descFactorial_ratio_le {T r l : ℕ} (hr : 1 ≤ r) (hlT : l ≤ T) :
    ((T.descFactorial l : ℕ) : ℝ) / (((T * r).descFactorial l : ℕ) : ℝ) ≤
      1 / (r : ℝ) ^ l := by
  rw [Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_prod_range]
  push_cast
  rw [← Finset.prod_div_distrib]
  have h0 : ∀ j ∈ Finset.range l, 0 ≤ ((T - j : ℕ) : ℝ) / ((T * r - j : ℕ) : ℝ) :=
    fun _ _ ↦ by positivity
  have hle : ∀ j ∈ Finset.range l,
      ((T - j : ℕ) : ℝ) / ((T * r - j : ℕ) : ℝ) ≤ 1 / (r : ℝ) := fun j hj ↦ by
    have hjT : j < T := lt_of_lt_of_le (Finset.mem_range.mp hj) hlT
    have hjTr : j < T * r := lt_of_lt_of_le hjT (Nat.le_mul_of_pos_right T hr)
    have hnat : (T - j) * r ≤ T * r - j := by
      rw [Nat.sub_mul]
      exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_right j hr) (T * r)
    have hden_pos : (0 : ℝ) < ((T * r - j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hjTr)
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    rw [div_le_div_iff₀ hden_pos hr_pos, one_mul]
    exact_mod_cast hnat
  exact (finset_prod_le_prod_real _ _ _ h0 hle).trans_eq
    (by rw [Finset.prod_const, Finset.card_range, one_div_pow])

/-- Uniform upper and lower bounds on $|\Delta|(T) W_\Delta(T)$ for all $T \ge 0$ and $r \ge 1$:
$0 \le |\Delta|(T) W_\Delta(T) \le \frac{1}{r^{n(\Delta) - 1}}$ when $k \ge 1$. -/
theorem doubleOrbit_mul_diagCycleWeight_le {T r k : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (Δ : DoubleOrbit T k) :
    0 ≤ (doubleOrbitCard T Δ : ℝ) * diagCycleWeight T r Δ ∧
      (doubleOrbitCard T Δ : ℝ) * diagCycleWeight T r Δ ≤
        1 / (r : ℝ) ^ (doubleOrbitNumDistinct Δ - 1) := by
  refine ⟨mul_nonneg (Nat.cast_nonneg _) (diagCycleWeight_nonneg T r Δ), ?_⟩
  set l := doubleOrbitNumDistinct Δ
  have hl_pos : 1 ≤ l := doubleOrbitNumDistinct_pos_of_pos hk Δ
  rcases lt_or_ge T l with hTl | hlT
  · rw [doubleOrbitCard_eq, Nat.choose_eq_zero_of_lt hTl, zero_mul, Nat.cast_zero, zero_mul]
    positivity
  · have hlTr : l ≤ T * r := hlT.trans (Nat.le_mul_of_pos_right T hr)
    have hchoose_pos : (0 : ℝ) < (Nat.choose (T * r) l : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hlTr)
    have hmeta_pos : (0 : ℝ) < (doubleOrbitMetaMultinomial Δ : ℝ) :=
      Nat.cast_pos.mpr (doubleOrbitMetaMultinomial_pos Δ)
    have hfac_pos : (0 : ℝ) < ((l !) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
    have hr_pow : (r : ℝ) ^ l = (r : ℝ) * (r : ℝ) ^ (l - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hl_pos, pow_succ']
    have hrew : (doubleOrbitCard T Δ : ℝ) * diagCycleWeight T r Δ =
        (r : ℝ) * (((T.descFactorial l : ℕ) : ℝ) / (((T * r).descFactorial l : ℕ) : ℝ)) := by
      rw [doubleOrbitCard_eq, diagCycleWeight_def]
      change ((Nat.choose T l * doubleOrbitMetaMultinomial Δ : ℕ) : ℝ) *
          ((r : ℝ) / ((Nat.choose (T * r) l : ℝ) * (doubleOrbitMetaMultinomial Δ : ℝ))) = _
      rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      push_cast
      field_simp [hchoose_pos.ne', hmeta_pos.ne', hfac_pos.ne']
    rw [hrew]
    have hprod := mul_le_mul_of_nonneg_left (prod_descFactorial_ratio_le hr hlT) hr_pos.le
    refine hprod.trans_eq ?_
    rw [hr_pow]
    field_simp [hr_pos.ne']

/-- Quantitative $O(T^{-1})$ difference bound for $|\Delta|(T) W_\Delta(T)$ when $T \ge 2 k$ and
$r \ge 1$:
$0 \le \frac{1}{r^{n(\Delta) - 1}} - |\Delta|(T) W_\Delta(T) \le
\frac{2 k^2}{r^{n(\Delta) - 1} T}$. -/
theorem doubleOrbit_mul_diagCycleWeight_sub_le {T r k : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (hT : 2 * k ≤ T) (Δ : DoubleOrbit T k) :
    0 ≤ 1 / (r : ℝ) ^ (doubleOrbitNumDistinct Δ - 1) -
        (doubleOrbitCard T Δ : ℝ) * diagCycleWeight T r Δ ∧
      1 / (r : ℝ) ^ (doubleOrbitNumDistinct Δ - 1) -
        (doubleOrbitCard T Δ : ℝ) * diagCycleWeight T r Δ ≤
        (2 * (k : ℝ) ^ 2) / ((r : ℝ) ^ (doubleOrbitNumDistinct Δ - 1) * (T : ℝ)) := by
  set l := doubleOrbitNumDistinct Δ
  have hl_pos : 1 ≤ l := doubleOrbitNumDistinct_pos_of_pos hk Δ
  have hlk : l ≤ k := (doubleOrbitNumDistinct_le_min Δ).trans (min_le_right _ _)
  have hlT : l ≤ T := by omega
  have hlTr : l ≤ T * r := hlT.trans (Nat.le_mul_of_pos_right T hr)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_pow : (r : ℝ) ^ l = (r : ℝ) * (r : ℝ) ^ (l - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hl_pos, pow_succ']
  let a : ℕ → ℝ := fun j ↦ ((r * (T - j) : ℕ) : ℝ) / ((T * r - j : ℕ) : ℝ)
  have hprod_eq : (doubleOrbitCard T Δ : ℝ) * diagCycleWeight T r Δ =
      (1 / (r : ℝ) ^ (l - 1)) * ∏ j ∈ Finset.range l, a j := by
    have hchoose_pos : (0 : ℝ) < (Nat.choose (T * r) l : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos hlTr)
    have hmeta_pos : (0 : ℝ) < (doubleOrbitMetaMultinomial Δ : ℝ) :=
      Nat.cast_pos.mpr (doubleOrbitMetaMultinomial_pos Δ)
    have hfac_pos : (0 : ℝ) < ((l !) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
    rw [doubleOrbitCard_eq, diagCycleWeight_def]
    change ((Nat.choose T l * doubleOrbitMetaMultinomial Δ : ℕ) : ℝ) *
        ((r : ℝ) / ((Nat.choose (T * r) l : ℝ) * (doubleOrbitMetaMultinomial Δ : ℝ))) = _
    have hprod_a : ∏ j ∈ Finset.range l, a j =
        (r : ℝ) ^ l * (((T.descFactorial l : ℕ) : ℝ) / (((T * r).descFactorial l : ℕ) : ℝ)) := by
      simp only [a, Nat.cast_mul, Finset.prod_div_distrib, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_range, Nat.descFactorial_eq_prod_range]
      push_cast
      ring
    rw [hprod_a, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.descFactorial_eq_factorial_mul_choose, hr_pow]
    push_cast
    field_simp [hchoose_pos.ne', hmeta_pos.ne', hfac_pos.ne', hr_pos.ne']
  have ha0 : ∀ j ∈ Finset.range l, 0 ≤ a j := fun j _ ↦ by dsimp [a]; positivity
  have ha1 : ∀ j ∈ Finset.range l, a j ≤ 1 := fun j hj ↦ by
    have hjT : j < T := lt_of_lt_of_le (Finset.mem_range.mp hj) hlT
    have hnat : r * (T - j) ≤ T * r - j := by
      rw [Nat.mul_sub_left_distrib, mul_comm r T]
      exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_left j hr) (T * r)
    exact div_le_one_of_le₀ (by exact_mod_cast hnat) (Nat.cast_nonneg _)
  obtain ⟨hlow, hhigh⟩ := one_sub_prod_le_sum (Finset.range l) a ha0 ha1
  have hterm : ∀ j ∈ Finset.range l, 1 - a j ≤ 2 * (k : ℝ) / (T : ℝ) := fun j hj ↦ by
    have hj_lt : j < l := Finset.mem_range.mp hj
    have hjT : j < T := lt_of_lt_of_le hj_lt hlT
    have hjTr : j < T * r := lt_of_lt_of_le hjT (Nat.le_mul_of_pos_right T hr)
    have hden_pos : (0 : ℝ) < ((T * r - j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hjTr)
    have hnum : 1 - a j = (((r - 1) * j : ℕ) : ℝ) / ((T * r - j : ℕ) : ℝ) := by
      dsimp [a]
      rw [one_sub_div hden_pos.ne']
      congr 1
      have hsub : (r - 1) * j + r * (T - j) = T * r - j := by
        zify [hr, hjT.le, hjTr.le]
        ring
      have hcast_eq :
          (((r - 1) * j : ℕ) : ℝ) + ((r * (T - j) : ℕ) : ℝ) = ((T * r - j : ℕ) : ℝ) := by
        exact_mod_cast hsub
      linarith
    rw [hnum, div_le_div_iff₀ hden_pos hT_pos]
    have h1 : (((r - 1) * j : ℕ) : ℝ) ≤ (k : ℝ) * (r : ℝ) := by
      have hn : (r - 1) * j ≤ r * k := Nat.mul_le_mul (Nat.sub_le r 1) (by omega)
      rw [mul_comm r k] at hn
      exact_mod_cast hn
    have h2 : (r : ℝ) * (T : ℝ) ≤ 2 * ((T * r - j : ℕ) : ℝ) := by
      have hn : r * T ≤ 2 * (T * r - j) := by
        have h2j : T ≤ 2 * (T - j) := by omega
        calc r * T ≤ r * (2 * (T - j)) := Nat.mul_le_mul_left r h2j
          _ = 2 * (r * (T - j)) := by ring
          _ ≤ 2 * (T * r - j) := by
            refine Nat.mul_le_mul_left 2 ?_
            rw [Nat.mul_sub_left_distrib, mul_comm r T]
            exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_left j hr) (T * r)
      exact_mod_cast hn
    calc (((r - 1) * j : ℕ) : ℝ) * (T : ℝ)
        ≤ ((k : ℝ) * (r : ℝ)) * (T : ℝ) := mul_le_mul_of_nonneg_right h1 hT_pos.le
      _ = (k : ℝ) * ((r : ℝ) * (T : ℝ)) := by ring
      _ ≤ (k : ℝ) * (2 * ((T * r - j : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
      _ = 2 * (k : ℝ) * ((T * r - j : ℕ) : ℝ) := by ring
  have hsum_le : ∑ j ∈ Finset.range l, (1 - a j) ≤ 2 * (k : ℝ) ^ 2 / (T : ℝ) := by
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hlkR : (l : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hlk
    calc (l : ℝ) * (2 * (k : ℝ) / (T : ℝ))
        ≤ (k : ℝ) * (2 * (k : ℝ) / (T : ℝ)) :=
          mul_le_mul_of_nonneg_right hlkR (by positivity)
      _ = 2 * (k : ℝ) ^ 2 / (T : ℝ) := by ring
  have hdiff_eq : 1 / (r : ℝ) ^ (l - 1) - (doubleOrbitCard T Δ : ℝ) * diagCycleWeight T r Δ =
      (1 / (r : ℝ) ^ (l - 1)) * (1 - ∏ j ∈ Finset.range l, a j) := by
    rw [hprod_eq]; ring
  rw [hdiff_eq]
  refine ⟨mul_nonneg (by positivity) hlow, ?_⟩
  exact (mul_le_mul_of_nonneg_left (hhigh.trans hsum_le) (by positivity)).trans_eq (by ring)

/-- Uniform upper bound on $|\Delta|(T) W_{d, \Delta}(T)$ for $T \ge 2 k$, $r \ge 1$, and
$n(\Delta) < d \le k$:
$|\Delta|(T) W_{d, \Delta}(T) \le
\frac{k^k}{r^{n(\Delta) - 1} T^{d - n(\Delta)}}$. -/
theorem doubleOrbit_mul_higherCycleWeight_le {T r k d : ℕ} (hr : 1 ≤ r) (hT : 2 * k ≤ T)
    (Δ : DoubleOrbit T k) (hlt : doubleOrbitNumDistinct Δ < d) (hdk : d ≤ k) :
    (doubleOrbitCard T Δ : ℝ) * higherCycleWeight T r d Δ ≤
      (k : ℝ) ^ k /
        ((r : ℝ) ^ (doubleOrbitNumDistinct Δ - 1) * (T : ℝ) ^ (d - doubleOrbitNumDistinct Δ)) := by
  set l := doubleOrbitNumDistinct Δ
  have hk : 1 ≤ k := by omega
  have hl_pos : 1 ≤ l := doubleOrbitNumDistinct_pos_of_pos hk Δ
  have hlT : l ≤ T := by omega
  have hdT : d ≤ T := by omega
  have hdTr : d ≤ T * r := hdT.trans (Nat.le_mul_of_pos_right T hr)
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hchoose_pos : (0 : ℝ) < (Nat.choose (T * r) d : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hdTr)
  have hd_fac_pos : (0 : ℝ) < ((d !) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hl_fac_pos : (0 : ℝ) < ((l !) : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos l)
  have hrew : (doubleOrbitCard T Δ : ℝ) * higherCycleWeight T r d Δ =
      ((doubleOrbitMetaMultinomial Δ : ℝ) * (Nat.stirlingSecond d l : ℝ)) *
        (r : ℝ) ^ (d - l + 1) *
        (((T.descFactorial l : ℕ) : ℝ) / (((T * r).descFactorial d : ℕ) : ℝ)) := by
    rw [doubleOrbitCard_eq, higherCycleWeight_def]
    change ((Nat.choose T l * doubleOrbitMetaMultinomial Δ : ℕ) : ℝ) *
        (((l ! * Nat.stirlingSecond d l : ℕ) : ℝ) *
          (r : ℝ) ^ (d - l + 1) / ((Nat.choose (T * r) d : ℝ) * ((d !) : ℝ))) = _
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
    push_cast
    field_simp [hchoose_pos.ne', hd_fac_pos.ne']
  have hmeta_stirling :
      (doubleOrbitMetaMultinomial Δ : ℝ) * (Nat.stirlingSecond d l : ℝ) ≤ (l : ℝ) ^ d := by
    have hz : (doubleOrbitMetaMultinomial Δ : ℝ) ≤ ((l !) : ℝ) :=
      Nat.cast_le.mpr (doubleOrbitMetaMultinomial_le_factorial Δ)
    have hst : (Nat.stirlingSecond d l : ℝ) ≤ (l : ℝ) ^ d / ((l !) : ℝ) :=
      stirlingSecond_le_pow_div_factorial d l
    calc (doubleOrbitMetaMultinomial Δ : ℝ) * (Nat.stirlingSecond d l : ℝ)
        ≤ ((l !) : ℝ) * ((l : ℝ) ^ d / ((l !) : ℝ)) :=
          mul_le_mul hz hst (Nat.cast_nonneg _) hl_fac_pos.le
      _ = (l : ℝ) ^ d := mul_div_cancel₀ _ hl_fac_pos.ne'
  have hdesc_split :
      ((T.descFactorial l : ℕ) : ℝ) / (((T * r).descFactorial d : ℕ) : ℝ) =
      (((T.descFactorial l : ℕ) : ℝ) / (((T * r).descFactorial l : ℕ) : ℝ)) *
        (∏ j ∈ Finset.Ico l d, (1 / ((T * r - j : ℕ) : ℝ))) := by
    rw [Nat.descFactorial_eq_prod_range (T * r) d, Nat.descFactorial_eq_prod_range (T * r) l]
    have hrange : Finset.range d = Finset.range l ∪ Finset.Ico l d := by
      rw [Finset.range_eq_Ico d, Finset.range_eq_Ico l,
        Finset.Ico_union_Ico_eq_Ico (Nat.zero_le l) hlt.le]
    have hdisj : Disjoint (Finset.range l) (Finset.Ico l d) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      have h1 := Finset.mem_range.mp hj1
      have h2 := (Finset.mem_Ico.mp hj2).1
      omega
    rw [hrange, Finset.prod_union hdisj]
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_const_one, one_div]
    ring
  have hico_le :
      ∏ j ∈ Finset.Ico l d, (1 / ((T * r - j : ℕ) : ℝ)) ≤
        2 ^ (d - l) / ((r : ℝ) ^ (d - l) * (T : ℝ) ^ (d - l)) := by
    have h0 : ∀ j ∈ Finset.Ico l d, 0 ≤ (1 : ℝ) / ((T * r - j : ℕ) : ℝ) :=
      fun _ _ ↦ by positivity
    have hterm : ∀ j ∈ Finset.Ico l d,
        (1 : ℝ) / ((T * r - j : ℕ) : ℝ) ≤ 2 / ((r : ℝ) * (T : ℝ)) := fun j hj ↦ by
      have hjd : j < d := (Finset.mem_Ico.mp hj).2
      have hjT : j < T := by omega
      have hjTr : j < T * r := lt_of_lt_of_le hjT (Nat.le_mul_of_pos_right T hr)
      have hden_pos : (0 : ℝ) < ((T * r - j : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hjTr)
      rw [div_le_div_iff₀ hden_pos (mul_pos hr_pos hT_pos), one_mul]
      have hnat : r * T ≤ 2 * (T * r - j) := by
        have h2j : T ≤ 2 * (T - j) := by omega
        calc r * T ≤ r * (2 * (T - j)) := Nat.mul_le_mul_left r h2j
          _ = 2 * (r * (T - j)) := by ring
          _ ≤ 2 * (T * r - j) := by
            refine Nat.mul_le_mul_left 2 ?_
            rw [Nat.mul_sub_left_distrib, mul_comm r T]
            exact Nat.sub_le_sub_left (Nat.le_mul_of_pos_left j hr) (T * r)
      exact_mod_cast hnat
    exact (finset_prod_le_prod_real _ _ _ h0 hterm).trans_eq (by
      rw [Finset.prod_const, Nat.card_Ico, div_pow, mul_pow])
  have hl_pow : (l : ℝ) ^ d ≤ (l : ℝ) ^ k :=
    pow_le_pow_right₀ (by exact_mod_cast hl_pos) hdk
  have h2_pow : (2 : ℝ) ^ (d - l) ≤ (2 : ℝ) ^ (k - l) :=
    pow_le_pow_right₀ (by norm_num) (by omega)
  have hratio_le : ((l : ℝ) / (k : ℝ)) ^ k * (2 : ℝ) ^ (k - l) ≤ 1 := by
    have hlk : l ≤ k := by omega
    have hsub : (l : ℝ) / (k : ℝ) = 1 - ((k - l : ℕ) : ℝ) / (k : ℝ) := by
      rw [Nat.cast_sub hlk]
      field_simp [hk_pos.ne']
      ring
    have hle_exp : (l : ℝ) / (k : ℝ) ≤ Real.exp (-(((k - l : ℕ) : ℝ) / (k : ℝ))) := by
      rw [hsub]
      linarith [Real.add_one_le_exp (-(((k - l : ℕ) : ℝ) / (k : ℝ)))]
    have hpow_k : ((l : ℝ) / (k : ℝ)) ^ k ≤
        (Real.exp (-(((k - l : ℕ) : ℝ) / (k : ℝ)))) ^ k :=
      pow_le_pow_left₀ (by positivity) hle_exp k
    have hexp_k : (Real.exp (-(((k - l : ℕ) : ℝ) / (k : ℝ)))) ^ k =
        (Real.exp (-1)) ^ (k - l) := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1
      field_simp [hk_pos.ne']
    have h2e : Real.exp (-1) * 2 ≤ 1 := by
      have h2_lt : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      rw [Real.exp_neg, inv_mul_eq_div]
      exact (div_le_one (Real.exp_pos 1)).mpr h2_lt.le
    calc ((l : ℝ) / (k : ℝ)) ^ k * (2 : ℝ) ^ (k - l)
        ≤ (Real.exp (-1)) ^ (k - l) * (2 : ℝ) ^ (k - l) := by
          rw [hexp_k] at hpow_k
          exact mul_le_mul_of_nonneg_right hpow_k (by positivity)
      _ = (Real.exp (-1) * 2) ^ (k - l) := by rw [← mul_pow]
      _ ≤ 1 ^ (k - l) := pow_le_pow_left₀ (by positivity) h2e _
      _ = 1 := one_pow _
  have hprod_le : (l : ℝ) ^ d * (2 : ℝ) ^ (d - l) ≤ (k : ℝ) ^ k := by
    calc (l : ℝ) ^ d * (2 : ℝ) ^ (d - l)
        ≤ (l : ℝ) ^ k * (2 : ℝ) ^ (k - l) :=
          mul_le_mul hl_pow h2_pow (by positivity) (by positivity)
      _ = (k : ℝ) ^ k * (((l : ℝ) / (k : ℝ)) ^ k * (2 : ℝ) ^ (k - l)) := by
          rw [div_pow]
          field_simp [hk_pos.ne']
      _ ≤ (k : ℝ) ^ k * 1 := mul_le_mul_of_nonneg_left hratio_le (by positivity)
      _ = (k : ℝ) ^ k := mul_one _
  rw [hrew, hdesc_split]
  have hcomb :
      ((doubleOrbitMetaMultinomial Δ : ℝ) * (Nat.stirlingSecond d l : ℝ)) *
          (r : ℝ) ^ (d - l + 1) *
          ((((T.descFactorial l : ℕ) : ℝ) / (((T * r).descFactorial l : ℕ) : ℝ)) *
            ∏ j ∈ Finset.Ico l d, (1 / ((T * r - j : ℕ) : ℝ))) ≤
      (l : ℝ) ^ d * (r : ℝ) ^ (d - l + 1) *
        ((1 / (r : ℝ) ^ l) * (2 ^ (d - l) / ((r : ℝ) ^ (d - l) * (T : ℝ) ^ (d - l)))) := by
    refine mul_le_mul (mul_le_mul hmeta_stirling le_rfl (by positivity) (by positivity))
      ?_ (by positivity) (by positivity)
    exact mul_le_mul (prod_descFactorial_ratio_le hr hlT) hico_le (by positivity) (by positivity)
  have hr_cancel' :
      (l : ℝ) ^ d * (r : ℝ) ^ (d - l + 1) *
          ((1 / (r : ℝ) ^ l) * (2 ^ (d - l) / ((r : ℝ) ^ (d - l) * (T : ℝ) ^ (d - l)))) =
        ((l : ℝ) ^ d * (2 : ℝ) ^ (d - l)) / ((r : ℝ) ^ (l - 1) * (T : ℝ) ^ (d - l)) := by
    have hexp1 : (d - l + 1) + (l - 1) = d := by omega
    have hexp2 : l + (d - l) = d := by omega
    have hrpow : (r : ℝ) ^ (d - l + 1) * (r : ℝ) ^ (l - 1) =
        (r : ℝ) ^ l * (r : ℝ) ^ (d - l) := by
      rw [← pow_add, ← pow_add, hexp1, hexp2]
    have hden_l : ((r : ℝ) ^ (d - l) * (T : ℝ) ^ (d - l) * (r : ℝ) ^ l) ≠ 0 := by positivity
    have hden_r : ((r : ℝ) ^ (l - 1) * (T : ℝ) ^ (d - l)) ≠ 0 := by positivity
    have hr_sub : (r : ℝ) ^ (d - l + 1) * ((1 / (r : ℝ) ^ l) *
        (2 ^ (d - l) / ((r : ℝ) ^ (d - l) * (T : ℝ) ^ (d - l)))) =
        (2 : ℝ) ^ (d - l) / ((r : ℝ) ^ (l - 1) * (T : ℝ) ^ (d - l)) := by
      rw [one_div_mul_eq_div, mul_div_assoc', mul_div_assoc', div_div, div_eq_div_iff hden_l hden_r]
      linear_combination (2 : ℝ) ^ (d - l) * (T : ℝ) ^ (d - l) * hrpow
    rw [mul_assoc, hr_sub]
    ring
  refine hcomb.trans ?_
  rw [hr_cancel']
  exact div_le_div_of_nonneg_right hprod_le (by positivity)

/-- Lifting of a permutation orbit $\gamma \in \bar{\mathcal{G}}_{T_0}(k)$ to a double orbit in
$G_T(k)$ for $T_0 \le T$. -/
def permOrbitCast {T₀ T k : ℕ} (hT : T₀ ≤ T) (γ : PermOrbit T₀ k) : DoubleOrbit T k :=
  Quotient.liftOn' γ
    (fun ℓ₀ : ExpIndex T₀ k ↦
      (Quotient.mk'' (Quotient.mk'' (fun j ↦ Fin.castLE hT (ℓ₀ j)) : PermOrbit T k) :
        DoubleOrbit T k))
    fun ℓ₁ ℓ₂ ⟨g, hg⟩ ↦ Quotient.sound ⟨1, Quotient.sound ⟨g⁻¹, funext fun j ↦ by
      have hj : ℓ₂ (g.symm (g j)) = ℓ₁ (g j) := congrFun hg (g j)
      rw [Equiv.symm_apply_apply] at hj
      exact congrArg (Fin.castLE hT) hj.symm⟩⟩

theorem doubleOrbitCast_sound {T₀ T k : ℕ} (hT : T₀ ≤ T) (γ₁ γ₂ : PermOrbit T₀ k)
    (h : (MulAction.orbitRel (Equiv.Perm (Fin T₀)) (PermOrbit T₀ k)).r γ₁ γ₂) :
    permOrbitCast hT γ₁ = permOrbitCast hT γ₂ := by
  obtain ⟨h₀, hh⟩ := h
  induction γ₁ using Quotient.inductionOn' with | h ℓ₁ =>
  induction γ₂ using Quotient.inductionOn' with | h ℓ₂ =>
  obtain ⟨g, hg⟩ := Quotient.exact (hh : h₀ • Quotient.mk'' ℓ₂ = Quotient.mk'' ℓ₁)
  have hg' : ∀ j : Fin k, ℓ₁ (g.symm j) = h₀ (ℓ₂ j) := fun j ↦ congrFun hg j
  let fExt : Fin T → Fin T := fun t ↦ if ht : t.1 < T₀ then Fin.castLE hT (h₀ ⟨t.1, ht⟩) else t
  have hinjExt : Set.InjOn fExt (Finset.univ : Finset (Fin T)) := by
    intro t₁ _ t₂ _ heq
    dsimp only [fExt] at heq
    by_cases ht₁ : t₁.1 < T₀ <;> by_cases ht₂ : t₂.1 < T₀
    · rw [dite_eq_left ht₁, dite_eq_left ht₂] at heq
      have h0eq := h₀.injective (Fin.castLE_injective hT heq)
      exact Fin.ext (by simpa using congrArg Fin.val h0eq)
    · rw [dite_eq_left ht₁, dite_eq_right ht₂] at heq
      have hlt : (Fin.castLE hT (h₀ ⟨t₁.1, ht₁⟩)).1 < T₀ := (h₀ ⟨t₁.1, ht₁⟩).2
      rw [heq] at hlt; exact absurd hlt ht₂
    · rw [dite_eq_right ht₁, dite_eq_left ht₂] at heq
      have hlt : (Fin.castLE hT (h₀ ⟨t₂.1, ht₂⟩)).1 < T₀ := (h₀ ⟨t₂.1, ht₂⟩).2
      rw [← heq] at hlt; exact absurd hlt ht₁
    · rw [dite_eq_right ht₁, dite_eq_right ht₂] at heq; exact heq
  obtain ⟨h', hh_eq⟩ := exists_perm_eqOn (Finset.univ : Finset (Fin T)) fExt hinjExt
  change (Quotient.mk'' (Quotient.mk'' (fun j ↦ Fin.castLE hT (ℓ₁ j)) : PermOrbit T k) :
      DoubleOrbit T k) =
    Quotient.mk'' (Quotient.mk'' (fun j ↦ Fin.castLE hT (ℓ₂ j)) : PermOrbit T k)
  refine Quotient.sound ⟨h', Quotient.sound ⟨g, funext fun j ↦ ?_⟩⟩
  change Fin.castLE hT (ℓ₁ (g.symm j)) = h' (Fin.castLE hT (ℓ₂ j))
  rw [hh_eq _ (Finset.mem_univ _)]
  dsimp only [fExt, Fin.val_castLE]
  rw [dite_eq_left (ℓ₂ j).2]
  simp only [Fin.eta, hg' j]

/-- Canonical embedding of a double orbit $\Delta_0 \in G_{T_0}(k)$ into $G_T(k)$ for $T_0 \le T$.
-/
def doubleOrbitCast {T₀ T k : ℕ} (hT : T₀ ≤ T) (Δ₀ : DoubleOrbit T₀ k) : DoubleOrbit T k :=
  Quotient.liftOn' Δ₀ (permOrbitCast hT) (doubleOrbitCast_sound hT)

@[simp]
theorem doubleOrbitNumDistinct_doubleOrbitCast {T₀ T k : ℕ} (hT : T₀ ≤ T)
    (Δ₀ : DoubleOrbit T₀ k) :
    doubleOrbitNumDistinct (doubleOrbitCast hT Δ₀) = doubleOrbitNumDistinct Δ₀ := by
  induction Δ₀ using Quotient.inductionOn' with | h γ₀ =>
  induction γ₀ using Quotient.inductionOn' with | h ℓ₀ =>
  rw [doubleOrbitCast, Quotient.liftOn'_mk'', permOrbitCast, Quotient.liftOn'_mk'',
    doubleOrbitNumDistinct_mk, doubleOrbitNumDistinct_mk]
  simp only [expIndexCard_eq]
  have himg : expIndexSupport (fun j ↦ Fin.castLE hT (ℓ₀ j)) =
      (expIndexSupport ℓ₀).image (Fin.castLE hT) := by
    ext t
    simp only [mem_expIndexSupport_iff, Finset.mem_image]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨ℓ₀ j, ⟨j, rfl⟩, hj⟩, ?_⟩
    rintro ⟨s, ⟨j, rfl⟩, hs⟩
    exact ⟨j, hs⟩
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hT)]

/-- Large-$T$ asymptotic convergence $|\Delta|(T) W_\Delta(T) = \frac{1}{r^{n(\Delta) - 1}} +
O(T^{-1})$ as $T \to \infty$ for $k \ge 1$ and $r \ge 1$. -/
theorem isBigO_doubleOrbit_mul_diagCycleWeight_sub {T₀ r k : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (Δ₀ : DoubleOrbit T₀ k) :
    (fun T : ℕ ↦
      if h : T₀ ≤ T then
        (doubleOrbitCard T (doubleOrbitCast h Δ₀) : ℝ) *
          diagCycleWeight T r (doubleOrbitCast h Δ₀) -
          1 / (r : ℝ) ^ (doubleOrbitNumDistinct Δ₀ - 1)
      else 0) =O[Filter.atTop] fun T : ℕ ↦ (T : ℝ)⁻¹ := by
  refine Asymptotics.isBigO_iff.mpr
    ⟨2 * (k : ℝ) ^ 2 / (r : ℝ) ^ (doubleOrbitNumDistinct Δ₀ - 1), ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨max T₀ (2 * k), fun T hT ↦ ?_⟩
  have hT₀ : T₀ ≤ T := (le_max_left _ _).trans hT
  have h2k : 2 * k ≤ T := (le_max_right _ _).trans hT
  rw [dite_eq_left hT₀]
  obtain ⟨hlow, hhigh⟩ := doubleOrbit_mul_diagCycleWeight_sub_le hk hr h2k (doubleOrbitCast hT₀ Δ₀)
  rw [doubleOrbitNumDistinct_doubleOrbitCast] at hlow hhigh
  rw [Real.norm_of_nonpos (sub_nonpos.mpr (sub_nonneg.mp hlow)), neg_sub]
  have hT_nn : (0 : ℝ) ≤ (T : ℝ)⁻¹ := by positivity
  rw [Real.norm_of_nonneg hT_nn]
  refine hhigh.trans_eq ?_
  ring

/-- Uniform large-$T$ asymptotic decay $|\Delta|(T) W_{d, \Delta}(T) \le
\frac{k^k}{r^{n(\Delta) - 1} T^{d - n(\Delta)}}$ for $T \ge \max(T_0, 2 k)$, $r \ge 1$, and
$n(\Delta) < d \le k$, with explicit universal constant $1$ independent of
$T_0, r, k, d, \Delta_0$. -/
theorem isBigOWith_doubleOrbit_mul_higherCycleWeight {T₀ r k d : ℕ} (hr : 1 ≤ r)
    (Δ₀ : DoubleOrbit T₀ k) (hlt : doubleOrbitNumDistinct Δ₀ < d) (hdk : d ≤ k) :
    Asymptotics.IsBigOWith 1 Filter.atTop
      (fun T : ℕ ↦
        if h : T₀ ≤ T then
          (doubleOrbitCard T (doubleOrbitCast h Δ₀) : ℝ) *
            higherCycleWeight T r d (doubleOrbitCast h Δ₀)
        else 0)
      fun T : ℕ ↦ ((k : ℝ) ^ k) /
        ((r : ℝ) ^ (doubleOrbitNumDistinct Δ₀ - 1) *
          (T : ℝ) ^ (d - doubleOrbitNumDistinct Δ₀)) := by
  rw [Asymptotics.isBigOWith_iff, Filter.eventually_atTop]
  refine ⟨max T₀ (2 * k), fun T hT ↦ ?_⟩
  have hT₀ : T₀ ≤ T := (le_max_left _ _).trans hT
  have h2k : 2 * k ≤ T := (le_max_right _ _).trans hT
  rw [dite_eq_left hT₀]
  have hlt' : doubleOrbitNumDistinct (doubleOrbitCast hT₀ Δ₀) < d := by
    rwa [doubleOrbitNumDistinct_doubleOrbitCast]
  have hle := doubleOrbit_mul_higherCycleWeight_le hr h2k (doubleOrbitCast hT₀ Δ₀) hlt' hdk
  rw [doubleOrbitNumDistinct_doubleOrbitCast] at hle
  have hnn1 : 0 ≤ (doubleOrbitCard T (doubleOrbitCast hT₀ Δ₀) : ℝ) *
      higherCycleWeight T r d (doubleOrbitCast hT₀ Δ₀) :=
    mul_nonneg (Nat.cast_nonneg _) (higherCycleWeight_nonneg _ _ _ _)
  have hnn2 : 0 ≤ ((k : ℝ) ^ k) /
      ((r : ℝ) ^ (doubleOrbitNumDistinct Δ₀ - 1) * (T : ℝ) ^ (d - doubleOrbitNumDistinct Δ₀)) := by
    positivity
  rw [Real.norm_of_nonneg hnn1, Real.norm_of_nonneg hnn2, one_mul]
  exact hle

/-- Large-$T$ asymptotic decay $|\Delta|(T) W_{d, \Delta}(T) =
O\bigl(\frac{k^k}{r^{n(\Delta) - 1} T^{d - n(\Delta)}}\bigr)$ as $T \to \infty$ for $r \ge 1$
and $n(\Delta) < d \le k$. -/
theorem isBigO_doubleOrbit_mul_higherCycleWeight {T₀ r k d : ℕ} (hr : 1 ≤ r)
    (Δ₀ : DoubleOrbit T₀ k) (hlt : doubleOrbitNumDistinct Δ₀ < d) (hdk : d ≤ k) :
    (fun T : ℕ ↦
      if h : T₀ ≤ T then
        (doubleOrbitCard T (doubleOrbitCast h Δ₀) : ℝ) *
          higherCycleWeight T r d (doubleOrbitCast h Δ₀)
      else 0) =O[Filter.atTop]
      fun T : ℕ ↦ ((k : ℝ) ^ k) /
        ((r : ℝ) ^ (doubleOrbitNumDistinct Δ₀ - 1) *
          (T : ℝ) ^ (d - doubleOrbitNumDistinct Δ₀)) :=
  (isBigOWith_doubleOrbit_mul_higherCycleWeight hr Δ₀ hlt hdk).isBigO

/-- Cycle-factor polynomial summation identity for factors $V \in B(\Gamma)$ with
$n(V) = n(\Gamma) = l$:
$\sum_{V \in B(\Gamma), n(V) = l} C_{V, \Gamma} V(v) = W_\Delta(T)
\sum_{\kappa \in \mathcal{M}(k, l)[\Delta]} \prod_{i=1}^{T r} \|v_i\|^{2 \kappa_i}$. -/
theorem counting_cycles_same_length {T r k l : ℕ} (hk : 1 ≤ k)
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {Δ : DoubleOrbit T k} {Γ : ExpFactorData T r k}
    (hΓ : Γ.toDoubleOrbit = Δ) (hl : Γ.numDistinct = l) (v : Fin (T * r) → S) :
    ∑ V ∈ (allAppearingFactors T r k Γ.index).filter (fun V ↦ V.numDistinct = l),
        permProb (AppearsInForPerm V Γ) • V.eval v =
      (diagCycleWeight T r Δ : ℂ) *
        ∑ κ ∈ multSetOfDoubleOrbit T r k l Δ,
          ((∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) : ℝ) : ℂ) := by
  classical
  have hnΔ : doubleOrbitNumDistinct Δ = l := (doubleOrbitNumDistinct_of_toDoubleOrbit hΓ).trans hl
  have hfreqΔ : doubleOrbitFrequency Δ = multFrequency (expIndexMult Γ.index) :=
    doubleOrbitFrequency_of_toDoubleOrbit hΓ
  have hmetaΔ : doubleOrbitMetaMultinomial Δ = metaMultinomial Γ.index :=
    doubleOrbitMetaMultinomial_of_toDoubleOrbit hΓ
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have hS_empty : (allAppearingFactors T 0 k Γ.index).filter (fun V ↦ V.numDistinct = l) = ∅ := by
      ext V
      simp only [Finset.notMem_empty, iff_false, Finset.mem_filter, not_and]
      intro _ _
      have hsum := V.sum_mult
      have hzero : ∑ i : Fin (T * 0), V.mult i = 0 := by simp
      omega
    have hM_empty : multSetOfDoubleOrbit T 0 k l Δ = ∅ := by
      ext κ
      simp only [Finset.notMem_empty, iff_false, mem_multSetOfDoubleOrbit_iff, mem_multSet_iff,
        not_and]
      intro hsum _
      have hzero : ∑ i : Fin (T * 0), κ i = 0 := by simp
      omega
    rw [hS_empty, hM_empty, Finset.sum_empty, Finset.sum_empty, mul_zero]
  · set S_V := (allAppearingFactors T r k Γ.index).filter (fun V ↦ V.numDistinct = l)
    have hV_mem_M : ∀ V ∈ S_V, V.mult ∈ multSetOfDoubleOrbit T r k l Δ := by
      intro V hV
      obtain ⟨hV_app, hV_card⟩ := Finset.mem_filter.mp hV
      rw [← hnΔ, mem_multSetOfDoubleOrbit_iff_eq, hnΔ]
      refine ⟨mem_multSet_iff.mpr ⟨V.sum_mult, ?_⟩, ?_⟩
      · have hsupp : (Finset.univ.filter fun i : Fin (T * r) ↦ 0 < V.mult i) = V.support := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, CycleFactor.mem_support_iff]
        rw [hsupp, ← cycleFactor_numDistinct_eq V]
        exact hV_card
      · rw [hfreqΔ, multFrequency_eq_iff_posMultiset_eq V.sum_mult (sum_expIndexMult Γ.index)]
        obtain ⟨π, hVπ⟩ := (mem_allAppearingFactors_iff Γ.index V).mp hV_app
        obtain ⟨γ, hγ, rfl⟩ := (mem_appearingFactors_iff_validCycle Γ.index π V).mp hVπ
        have hdiag : γ.toCycleFactor.isDiagonal :=
          (diagonal_of_appearsIn_of_numDistinct_eq.{0} hV_app (hV_card.trans hl.symm)).1
        obtain ⟨pos, hpos⟩ := (mem_appearingFactors_iff Γ.index π γ.toCycleFactor).mp hVπ
        have hconst : ∀ j : Fin k, pos j = pos ⟨0, hk⟩ := by
          have hstep : ∀ n : ℕ, pos (finNext^[n] ⟨0, hk⟩) = pos ⟨0, hk⟩ := by
            intro n; induction n with
            | zero => rfl
            | succ n ih =>
              rw [Function.iterate_succ_apply']
              set j := finNext^[n] ⟨0, hk⟩
              have hedge : (permVertex π (Γ.index j) (pos j),
                  permVertex π (Γ.index j) (pos (finNext j))) ∈ γ.toCycleFactor.edges := by
                rw [← hpos]; exact Multiset.mem_map.mpr ⟨j, Finset.mem_univ j, rfl⟩
              have hp : permVertex π (Γ.index j) (pos j) =
                  permVertex π (Γ.index j) (pos (finNext j)) :=
                (cycleFactor_isDiagonal_iff _).mp hdiag _ hedge
              exact (congrArg Prod.snd (@permVertex_injective T r π
                (Γ.index j, pos j) (Γ.index j, pos (finNext j)) hp)).symm.trans ih
          intro j
          have hj : finNext^[j.1] ⟨0, hk⟩ = j := by
            ext; rw [iterate_finNext_val_aux j.1 ⟨0, hk⟩, zero_add, Nat.mod_eq_of_lt j.2]
          exact hj ▸ hstep j.1
        set q := pos ⟨0, hk⟩
        have hpos_const : pos = fun _ ↦ q := funext hconst
        have hmult_pv : ∀ t : Fin T, γ.toCycleFactor.mult (permVertex π t q) =
            expIndexMult Γ.index t := fun t ↦ by
          rw [cycleFactor_mult_eq, ← hpos, hpos_const, Multiset.filter_map, Multiset.card_map,
            expIndexMult_eq]
          congr 2
          refine Multiset.filter_congr fun j _ ↦ ?_
          dsimp only [Function.comp_apply]
          exact Iff.intro
            (fun h ↦ congrArg Prod.fst (@permVertex_injective T r π (Γ.index j, q) (t, q) h))
            (fun h ↦ congrArg (fun x ↦ permVertex π x q) h)
        have himg_eq : Γ.support.image (fun t ↦ permVertex π t q) = γ.toCycleFactor.support := by
          refine Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_
          · obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hx
            rw [γ.toCycleFactor.mem_support_iff, hmult_pv t]
            rw [expFactorData_support_eq, mem_expIndexSupport_iff_pos_mult] at ht
            exact ht
          · have hG_card : Γ.support.card = l := by
              rw [expFactorData_support_eq, ← expIndexCard_eq, ← hl]
              rfl
            rw [Finset.card_image_of_injective _ (fun t₁ t₂ h ↦
              congrArg Prod.fst (@permVertex_injective T r π (t₁, q) (t₂, q) h)),
              ← cycleFactor_numDistinct_eq, hV_card, hG_card]
        have h1 : ((Finset.univ.val.map γ.toCycleFactor.mult).filter (0 < ·)) =
            γ.toCycleFactor.support.val.map γ.toCycleFactor.mult := by
          ext n
          rw [Multiset.count_filter, Multiset.count_map, Multiset.count_map]
          split_ifs with hn
          · change (Finset.univ.filter fun x ↦ n = γ.toCycleFactor.mult x).card =
              (γ.toCycleFactor.support.filter fun x ↦ n = γ.toCycleFactor.mult x).card
            simp only [Finset.card_filter]
            exact (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦ by
              rw [CycleFactor.mem_support_iff] at hx
              simp [show n ≠ γ.toCycleFactor.mult x by omega]).symm
          · symm
            change (γ.toCycleFactor.support.filter fun x ↦ n = γ.toCycleFactor.mult x).card = 0
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro x hx
            obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
            have hpos := (γ.toCycleFactor.mem_support_iff x).mp hx1
            omega
        have h2 : ((Finset.univ.val.map (expIndexMult Γ.index)).filter (0 < ·)) =
            Γ.support.val.map (expIndexMult Γ.index) := by
          ext n
          rw [Multiset.count_filter, Multiset.count_map, Multiset.count_map]
          split_ifs with hn
          · change (Finset.univ.filter fun t ↦ n = expIndexMult Γ.index t).card =
              (Γ.support.filter fun t ↦ n = expIndexMult Γ.index t).card
            simp only [Finset.card_filter]
            exact (Finset.sum_subset (Finset.subset_univ _) fun t _ ht ↦ by
              rw [expFactorData_support_eq, mem_expIndexSupport_iff_pos_mult] at ht
              simp [show n ≠ expIndexMult Γ.index t by omega]).symm
          · symm
            change (Γ.support.filter fun t ↦ n = expIndexMult Γ.index t).card = 0
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro t ht
            obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
            rw [expFactorData_support_eq, mem_expIndexSupport_iff_pos_mult] at ht1
            omega
        rw [h1, h2, ← himg_eq, Finset.image_val_of_injOn (fun t₁ _ t₂ _ h ↦
          congrArg Prod.fst (@permVertex_injective T r π (t₁, q) (t₂, q) h)), Multiset.map_map]
        exact Multiset.map_congr rfl fun t _ ↦ hmult_pv t
    have hV_inj : Set.InjOn (fun V : CycleFactor (T * r) k ↦ V.mult) S_V := by
      intro V₁ hV₁ V₂ hV₂ heq
      obtain ⟨hV₁_app, hV₁_card⟩ := Finset.mem_filter.mp hV₁
      obtain ⟨hV₂_app, hV₂_card⟩ := Finset.mem_filter.mp hV₂
      have hdiag₁ :=
        (diagonal_of_appearsIn_of_numDistinct_eq.{0} hV₁_app (hV₁_card.trans hl.symm)).1
      have hdiag₂ :=
        (diagonal_of_appearsIn_of_numDistinct_eq.{0} hV₂_app (hV₂_card.trans hl.symm)).1
      rw [CycleFactor.eq_ofDiag_of_isDiagonal hdiag₁, CycleFactor.eq_ofDiag_of_isDiagonal hdiag₂]
      congr 1
    have hV_surj : ∀ κ ∈ multSetOfDoubleOrbit T r k l Δ, ∃ V ∈ S_V, V.mult = κ := by
      intro κ hκ
      rw [← hnΔ, mem_multSetOfDoubleOrbit_iff_eq, hnΔ] at hκ
      obtain ⟨hκ_mem, hκ_freq⟩ := hκ
      obtain ⟨hsum, hcard⟩ := mem_multSet_iff.mp hκ_mem
      let V : CycleFactor (T * r) k := CycleFactor.ofDiag κ hsum
      have hV_mult : V.mult = κ := funext (CycleFactor.mult_ofDiag κ hsum)
      have hV_card : V.numDistinct = l := by
        have hsupp : V.support = Finset.univ.filter fun i : Fin (T * r) ↦ 0 < κ i := by
          ext i
          simp only [CycleFactor.mem_support_iff, Finset.mem_filter, Finset.mem_univ, true_and,
            hV_mult]
        rw [cycleFactor_numDistinct_eq, hsupp, hcard]
      have hV_app : V ∈ allAppearingFactors T r k Γ.index := by
        obtain ⟨eV, heV⟩ := exists_multFrequencySupportEquiv κ hsum
        obtain ⟨eG, heG⟩ :=
          exists_multFrequencySupportEquiv (expIndexMult Γ.index) (sum_expIndexMult Γ.index)
        let eCast : { j : Fin k // 0 < (multFrequency (expIndexMult Γ.index)).val j } ≃
            { j : Fin k // 0 < (multFrequency κ).val j } :=
          Equiv.subtypeEquivRight fun j ↦ by rw [← hfreqΔ, ← hκ_freq]
        let ψ : { t : Fin T // 0 < expIndexMult Γ.index t } ≃ { i : Fin (T * r) // 0 < κ i } :=
          (eG.symm.trans eCast).trans eV
        have hψ_mult : ∀ t : { t : Fin T // 0 < expIndexMult Γ.index t },
            κ (ψ t).1 = expIndexMult Γ.index t.1 := fun t ↦ by
          have h2 := heV (eCast (eG.symm t))
          have h1 := heG (eG.symm t)
          have hcast_at : (multFrequency κ).val (eCast (eG.symm t)).1 =
              (multFrequency (expIndexMult Γ.index)).val (eG.symm t).1 :=
            congrArg (fun f : Frequency k ↦ f.val (eG.symm t).1) (hκ_freq.trans hfreqΔ)
          change κ (eV (eCast (eG.symm t))).1 = expIndexMult Γ.index t.1
          rw [h2, hcast_at, ← h1, Equiv.apply_symm_apply]
        let q₀ : Fin r := ⟨0, hr⟩
        let B₀ : Finset (Fin (T * r)) :=
          Γ.support.image fun t ↦ cycleBlockEquiv T r (t, q₀)
        let fMap : Fin (T * r) → Fin (T * r) := fun u ↦
          if hu : ((cycleBlockEquiv T r).symm u).1 ∈ Γ.support ∧
              ((cycleBlockEquiv T r).symm u).2 = q₀ then
            (ψ ⟨((cycleBlockEquiv T r).symm u).1,
              (mem_expIndexSupport_iff_pos_mult Γ.index _).mp hu.1⟩).1
          else u
        have hinjB₀ : Set.InjOn fMap B₀ := by
          intro u₁ hu₁ u₂ hu₂ heq
          obtain ⟨t₁, ht₁, rfl⟩ := Finset.mem_image.mp hu₁
          obtain ⟨t₂, ht₂, rfl⟩ := Finset.mem_image.mp hu₂
          have hcond₁ : ((cycleBlockEquiv T r).symm (cycleBlockEquiv T r (t₁, q₀))).1 ∈ Γ.support ∧
              ((cycleBlockEquiv T r).symm (cycleBlockEquiv T r (t₁, q₀))).2 = q₀ := by
            simp [ht₁]
          have hcond₂ : ((cycleBlockEquiv T r).symm (cycleBlockEquiv T r (t₂, q₀))).1 ∈ Γ.support ∧
              ((cycleBlockEquiv T r).symm (cycleBlockEquiv T r (t₂, q₀))).2 = q₀ := by
            simp [ht₂]
          dsimp only [fMap] at heq
          rw [dite_eq_left hcond₁, dite_eq_left hcond₂] at heq
          have ht_eq : t₁ = t₂ := by
            have := congrArg Subtype.val (ψ.injective (Subtype.ext heq))
            simpa using this
          rw [ht_eq]
        obtain ⟨π, hπ⟩ := exists_perm_eqOn B₀ fMap hinjB₀
        have hπ_pv : ∀ (t : Fin T) (ht : t ∈ Γ.support),
            permVertex π t q₀ = (ψ ⟨t, (mem_expIndexSupport_iff_pos_mult Γ.index t).mp ht⟩).1 := by
          intro t ht
          have hmemB₀ : cycleBlockEquiv T r (t, q₀) ∈ B₀ := Finset.mem_image_of_mem _ ht
          have hcond : ((cycleBlockEquiv T r).symm (cycleBlockEquiv T r (t, q₀))).1 ∈ Γ.support ∧
              ((cycleBlockEquiv T r).symm (cycleBlockEquiv T r (t, q₀))).2 = q₀ := by
            simp [ht]
          rw [permVertex_eq, hπ _ hmemB₀]
          dsimp only [fMap]
          rw [dite_eq_left hcond]
          simp
        rw [mem_allAppearingFactors_iff]
        refine ⟨π, (mem_appearingFactors_iff Γ.index π V).mpr ⟨fun _ ↦ q₀, ?_⟩⟩
        ext ⟨a, b⟩
        have hcountL : (Multiset.map (fun j : Fin k ↦
            (permVertex π (Γ.index j) q₀, permVertex π (Γ.index j) q₀)) Finset.univ.val).count
            (a, b) = if a = b then κ a else 0 := by
          rw [Multiset.count_eq_card_filter_eq, Multiset.filter_map, Multiset.card_map]
          split_ifs with hab
          · subst hab
            by_cases ha : 0 < κ a
            · obtain ⟨t, ht⟩ := ψ.surjective ⟨a, ha⟩
              have ht_mem : t.1 ∈ Γ.support :=
                (mem_expIndexSupport_iff_pos_mult Γ.index t.1).mpr t.2
              have hpa : permVertex π t.1 q₀ = a :=
                (hπ_pv t.1 ht_mem).trans (congrArg Subtype.val ht)
              have hfilt : (Finset.univ.val.filter fun j : Fin k ↦
                  (a, a) = (permVertex π (Γ.index j) q₀, permVertex π (Γ.index j) q₀)) =
                  (Finset.univ.filter fun j : Fin k ↦ Γ.index j = t.1).val := by
                refine Multiset.filter_congr fun j _ ↦ ?_
                simp only [Prod.mk.injEq, and_self]
                exact Iff.intro
                  (fun h ↦ (congrArg Prod.fst (@permVertex_injective T r π
                    (t.1, q₀) (Γ.index j, q₀) (hpa.trans h))).symm)
                  (fun h ↦ hpa.symm.trans (congrArg (fun x ↦ permVertex π x q₀) h.symm))
              change (Finset.univ.val.filter fun j : Fin k ↦
                (a, a) = (permVertex π (Γ.index j) q₀, permVertex π (Γ.index j) q₀)).card = κ a
              rw [hfilt, Finset.card_val, ← expIndexMult_eq, ← hψ_mult t,
                congrArg Subtype.val ht]
            · have hza : κ a = 0 := by omega
              rw [hza, Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
              intro j hj
              rw [Multiset.mem_filter] at hj
              have hpa := hπ_pv (Γ.index j) ((mem_expIndexSupport_iff Γ.index _).mpr ⟨j, rfl⟩)
              have hfst : a = permVertex π (Γ.index j) q₀ := (Prod.mk.inj hj.2).1
              rw [← hfst] at hpa
              have hpos_a : 0 < κ a := hpa ▸ (ψ _).2
              omega
          · rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
            intro j hj
            rw [Multiset.mem_filter] at hj
            exact hab ((Prod.mk.inj hj.2).1.trans (Prod.mk.inj hj.2).2.symm)
        have hcountR : V.edges.count (a, b) = if a = b then κ a else 0 := by
          rw [CycleFactor.ofDiag_edges, Multiset.count_bind]
          change (∑ i : Fin (T * r), (Multiset.replicate (κ i) (i, i)).count (a, b)) =
            if a = b then κ a else 0
          split_ifs with hab
          · subst hab
            rw [Finset.sum_eq_single a (fun i _ hi ↦ by
                rw [Multiset.count_replicate, ite_eq_right]
                intro h
                exact False.elim (hi (Prod.mk.inj h).1))
              (fun h ↦ False.elim (h (Finset.mem_univ a))), Multiset.count_replicate,
              ite_eq_left rfl]
          · exact Finset.sum_eq_zero fun i _ ↦ by
              rw [Multiset.count_replicate, ite_eq_right]
              intro h
              exact False.elim (hab ((Prod.mk.inj h).1.symm.trans (Prod.mk.inj h).2))
        exact hcountL.trans hcountR.symm
      exact ⟨V, Finset.mem_filter.mpr ⟨hV_app, hV_card⟩, hV_mult⟩
    rw [Finset.mul_sum]
    refine Finset.sum_nbij (fun V ↦ V.mult) hV_mem_M hV_inj hV_surj fun V hV ↦ ?_
    obtain ⟨hV_app, hV_card⟩ := Finset.mem_filter.mp hV
    have hprob := permProb_appearsInForPerm_eq hk hV_app (hV_card.trans hl.symm)
    have heval := (diagonal_of_appearsIn_of_numDistinct_eq hV_app (hV_card.trans hl.symm)).2 v
    have hprod_eq : ∏ i ∈ V.support, ‖v i‖ ^ (2 * V.mult i) =
        ∏ i : Fin (T * r), ‖v i‖ ^ (2 * V.mult i) :=
      Finset.prod_subset (Finset.subset_univ _) fun i _ hi ↦ by
        rw [V.mult_eq_zero_of_notMem_support hi, mul_zero, pow_zero]
    rw [hprob, hV_card, ← hnΔ, ← hmetaΔ, ← diagCycleWeight_def, heval, hprod_eq, Algebra.smul_def]
    rfl

/-- Termwise-norm polynomial upper bound for factors $V \in B(\Gamma)$ with $n(V) > n(\Gamma) = l$:
$\sum_{V \in B(\Gamma), n(V) > l} \|C_{V, \Gamma} V(v)\| \le
\sum_{d = l + 1}^{k} W_{d, \Delta}(T) \sum_{\kappa \in \mathcal{M}(k, d)[\Delta]}
\binom{k}{\kappa} \prod_{i=1}^{T r} \|v_i\|^{2 \kappa_i}$. -/
theorem sum_norm_counting_cycles_higher {T r k l : ℕ}
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {Δ : DoubleOrbit T k} {Γ : ExpFactorData T r k}
    (hΓ : Γ.toDoubleOrbit = Δ) (hl : Γ.numDistinct = l) (v : Fin (T * r) → S) :
    ∑ V ∈ (allAppearingFactors T r k Γ.index).filter (fun V ↦ l < V.numDistinct),
        ‖permProb (AppearsInForPerm V Γ) • V.eval v‖ ≤
      ∑ d ∈ Finset.Icc (l + 1) k, higherCycleWeight T r d Δ *
        ∑ κ ∈ multSetOfDoubleOrbit T r k d Δ,
          (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hS_empty : (allAppearingFactors T r 0 Γ.index).filter (fun V ↦ l < V.numDistinct) = ∅ := by
      ext V
      simp only [Finset.notMem_empty, iff_false, Finset.mem_filter, not_and]
      intro _ hlt
      have := V.numDistinct_le
      omega
    rw [hS_empty, Finset.sum_empty]
    exact Finset.sum_nonneg fun d _ ↦ mul_nonneg (higherCycleWeight_nonneg T r d Δ)
      (Finset.sum_nonneg fun κ _ ↦ mul_nonneg (Nat.cast_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _))
  · have hℓ : (Quotient.mk'' (Quotient.mk'' Γ.index : PermOrbit T k) : DoubleOrbit T k) = Δ := by
      rw [← hΓ, ExpFactorData.toDoubleOrbit_def]
    have hl' : expIndexCard Γ.index = l := hl
    have hterm_le : ∀ V ∈ (allAppearingFactors T r k Γ.index).filter (fun V ↦ l < V.numDistinct),
        ‖permProb (AppearsInForPerm V Γ) • V.eval v‖ ≤
          ((1 / (((T * r)!) : ℝ)) *
            ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
              V ∈ appearingFactors T r k Γ.index π), (posMult Γ.index π V : ℝ)) *
            ‖V.eval v‖ := fun V _ ↦ by
      have hp_nn : 0 ≤ permProb (AppearsInForPerm V Γ) := by
        rw [permProb_def]; positivity
      rw [norm_smul, Real.norm_of_nonneg hp_nn]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      rw [permProb_def]
      have hcard_le : ((Finset.univ.filter (AppearsInForPerm V Γ)).card : ℝ) ≤
          ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
            V ∈ appearingFactors T r k Γ.index π), (posMult Γ.index π V : ℝ) := by
        rw [Finset.card_eq_sum_ones, Nat.cast_sum]
        refine Finset.sum_le_sum fun π hπ ↦ ?_
        have hVπ : V ∈ appearingFactors T r k Γ.index π := (Finset.mem_filter.mp hπ).2
        exact_mod_cast posMult_pos_of_mem hVπ
      calc ((Finset.univ.filter (AppearsInForPerm V Γ)).card : ℝ) / (((T * r)!) : ℝ)
          = (1 / (((T * r)!) : ℝ)) * ((Finset.univ.filter (AppearsInForPerm V Γ)).card : ℝ) := by
              ring
        _ ≤ (1 / (((T * r)!) : ℝ)) *
              ∑ π ∈ Finset.univ.filter (fun π : Equiv.Perm (Fin (T * r)) ↦
                V ∈ appearingFactors T r k Γ.index π), (posMult Γ.index π V : ℝ) :=
            mul_le_mul_of_nonneg_left hcard_le (by positivity)
    exact (Finset.sum_le_sum hterm_le).trans (sum_posMult_counting_cycles_higher hk hℓ hl' v)

/-- Cycle-factor polynomial upper bound for factors $V \in B(\Gamma)$ with $n(V) > n(\Gamma) = l$:
$\bigl\| \sum_{V \in B(\Gamma), n(V) > l} C_{V, \Gamma} V(v) \bigr\| \le
\sum_{d = l + 1}^{k} W_{d, \Delta}(T) \sum_{\kappa \in \mathcal{M}(k, d)[\Delta]}
\binom{k}{\kappa} \prod_{i=1}^{T r} \|v_i\|^{2 \kappa_i}$. -/
theorem counting_cycles_higher {T r k l : ℕ}
    {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℂ S]
    {Δ : DoubleOrbit T k} {Γ : ExpFactorData T r k}
    (hΓ : Γ.toDoubleOrbit = Δ) (hl : Γ.numDistinct = l) (v : Fin (T * r) → S) :
    ‖∑ V ∈ (allAppearingFactors T r k Γ.index).filter (fun V ↦ l < V.numDistinct),
        permProb (AppearsInForPerm V Γ) • V.eval v‖ ≤
      ∑ d ∈ Finset.Icc (l + 1) k, higherCycleWeight T r d Δ *
        ∑ κ ∈ multSetOfDoubleOrbit T r k d Δ,
          (Nat.multinomial Finset.univ κ : ℝ) * ∏ i : Fin (T * r), ‖v i‖ ^ (2 * κ i) :=
  (norm_sum_le _ _).trans (sum_norm_counting_cycles_higher hΓ hl v)

end CycleCountingAsymptotics

end arxiv_2412_12413
end Papers
