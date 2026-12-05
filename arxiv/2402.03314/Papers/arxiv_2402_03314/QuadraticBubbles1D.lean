module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Constantin Bacuta, Daniel Hayes, Tyler
   O'Grady, "Results on a Mixed Finite Element Approach for a Model Convection-Diffusion
   Problem", arXiv:2402.03314 (v1), https://arxiv.org/abs/2402.03314. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_03314.MeshBasis1D

import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Generic and Uniform-Mesh Quadratic Bubbles in 1D

Generic interval quadratic bubble `B(x) = (4 / (b - a)²) (x - a) (b - x)` and uniform-mesh
quadratic bubbles `B_i` (`\label{eq:B-prop}`), their integrals, mutual `H¹₀(0, 1)` orthogonality,
and total bubble sum `∑ B_i` from Section 4.3 of Constantin Bacuta, Daniel Hayes, and Tyler O'Grady,
*Results on a Mixed Finite Element Approach for a Model Convection-Diffusion Problem*
(`arXiv:2402.03314v1`).

## Main declarations

* `Papers.«arxiv-2402.03314».genericBubble`, `Papers.«arxiv-2402.03314».genericBubbleDeriv`,
  `Papers.«arxiv-2402.03314».integral_genericBubble`,
  `Papers.«arxiv-2402.03314».integral_genericBubbleDeriv`, and
  `Papers.«arxiv-2402.03314».integral_genericBubbleDeriv_sq`: generic bubble moments on `[a, b]`.
* `Papers.«arxiv-2402.03314».integral_bubbleH10_cell`,
  `Papers.«arxiv-2402.03314».integral_bubbleH10`,
  `Papers.«arxiv-2402.03314».dirichletInner_bubbleH10`, and
  `Papers.«arxiv-2402.03314».dirichletSeminorm_bubbleH10_sq`: uniform-mesh quadratic bubble cell
  integrals and `H¹₀(0, 1)` Gram orthogonality.
* `Papers.«arxiv-2402.03314».bubbleSumH10` and `Papers.«arxiv-2402.03314».integral_bubbleSumH10`:
  total bubble sum `∑_{i=0}^{n-1} B_i` and total integral `2 / 3`.

## Source correspondence (`arXiv:2402.03314v1`, `AA-ResultsOnFE4CR.tex`)

* Generic and mesh bubble identities (`\label{eq:B-prop}`, `L902–913`, `L937`, `L1012`):
  `genericBubble`, `genericBubbleDeriv`, `integral_genericBubble`, `integral_genericBubbleDeriv`,
  `integral_genericBubbleDeriv_sq`, `integral_bubbleH10_cell`, `dirichletInner_bubbleH10`,
  `bubbleSumH10`, `integral_bubbleSumH10`.
-/

public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace Papers.arxiv_2402_03314

/-! ### Private Measure-Theory and Interval-Integral Helpers -/

private lemma cell_Ioo_subset_unit {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    Ioo (meshNode n j.1) (meshNode n (j.1 + 1)) ⊆ Ioo (0 : ℝ) 1 := fun _ hx ↦
  ⟨lt_of_le_of_lt (meshNode_mem_Icc hn (k := j.1) (by omega)).1 hx.1,
    lt_of_lt_of_le hx.2 (meshNode_mem_Icc hn (k := j.1 + 1) (by omega)).2⟩

private lemma intervalIntegrable_l2_mul (f g : L2Unit) :
    IntervalIntegrable (fun x ↦ f x * g x) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  have h : Integrable (fun x ↦ f x * g x) (volume.restrict (Ioo (0 : ℝ) 1)) := by
    simpa [RCLike.inner_apply, mul_comm] using MeasureTheory.L2.integrable_inner (𝕜 := ℝ) f g
  exact h

private lemma intervalIntegrable_value_zero_one (v : H10Unit) :
    IntervalIntegrable (fun x ↦ TauCeti.W1p.value (v : H1Unit) x) volume 0 1 := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) 1)) := ⟨by simp⟩
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one]
  exact (Lp.memLp (TauCeti.W1p.value (v : H1Unit))).integrable (by norm_num : (1 : ENNReal) ≤ 2)

private lemma intervalIntegral_congr_ae_Ioo {f g : ℝ → ℝ}
    (h : f =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] g) :
    ∫ x in (0 : ℝ)..1, f x = ∫ x in (0 : ℝ)..1, g x := by
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae h

private lemma intervalIntegral_congr_ae_cell {n : ℕ} (hn : 1 ≤ n) (k : Fin n) {f g : ℝ → ℝ}
    (h : ∀ᵐ x ∂volume.restrict (Ioo (0 : ℝ) 1),
      x ∈ Ioo (meshNode n k.1) (meshNode n (k.1 + 1)) → f x = g x) :
    ∫ x in meshNode n k.1..meshNode n (k.1 + 1), f x =
      ∫ x in meshNode n k.1..meshNode n (k.1 + 1), g x := by
  have hle : meshNode n k.1 ≤ meshNode n (k.1 + 1) := meshNode_mono n (Nat.le_succ k.1)
  rw [intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le hle, integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  change ∀ᵐ x ∂volume.restrict (Ioo (meshNode n k.1) (meshNode n (k.1 + 1))), _
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_imp_of_ae_restrict h] with x hx hxk
  exact hx (cell_Ioo_subset_unit hn k hxk) hxk

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ s, f i x) volume a b := by
  induction s using Finset.cons_induction with
  | empty => simp [intervalIntegrable_const]
  | cons i s _ ih =>
    simp only [Finset.sum_cons]
    exact (hf i (Finset.mem_cons_self i s)).add
      (ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk))

private lemma intervalIntegral_finset_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    ∫ x in a..b, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in a..b, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s _ ih =>
    simp only [Finset.sum_cons]
    rw [intervalIntegral.integral_add (hf i (Finset.mem_cons_self i s))
      (intervalIntegrable_finset_sum s fun k hk ↦ hf k (Finset.mem_cons_of_mem hk)),
      ih fun k hk ↦ hf k (Finset.mem_cons_of_mem hk)]

private lemma coeFn_sum_smul_l2Unit {ι : Type*} (s : Finset ι) (c : ι → ℝ) (g : ι → L2Unit) :
    ((∑ i ∈ s, c i • g i : L2Unit) : ℝ → ℝ) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ∑ i ∈ s, c i * g i x := by
  induction s using Finset.cons_induction with
  | empty => rw [Finset.sum_empty]; exact Lp.coeFn_zero ℝ 2 (volume.restrict (Ioo (0 : ℝ) 1))
  | cons a s _ ih =>
    simp only [Finset.sum_cons]
    filter_upwards [ih, Lp.coeFn_add (c a • g a) (∑ i ∈ s, c i • g i),
      Lp.coeFn_smul (c a) (g a)] with x hih hadd hsmul
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hih]

/-! ### Generic and Uniform-Mesh Quadratic Bubble Identities (`\label{eq:B-prop}`) -/

/-- Generic quadratic bubble `B(x) = (4 / (b - a)²) (x - a) (b - x)` on `[a, b]` (`L904`). -/
def genericBubble (a b x : ℝ) : ℝ :=
  (4 / (b - a) ^ 2) * (x - a) * (b - x)

theorem genericBubble_def (a b x : ℝ) :
    genericBubble a b x = (4 / (b - a) ^ 2) * (x - a) * (b - x) := by
  rfl

@[simp]
theorem genericBubble_apply (a b x : ℝ) :
    genericBubble a b x = (4 / (b - a) ^ 2) * (x - a) * (b - x) := by
  rfl

/-- Derivative `B'(x) = (4 / (b - a)²) (a + b - 2x)` of `genericBubble a b` (`L904–910`). -/
def genericBubbleDeriv (a b x : ℝ) : ℝ :=
  (4 / (b - a) ^ 2) * (a + b - 2 * x)

theorem genericBubbleDeriv_def (a b x : ℝ) :
    genericBubbleDeriv a b x = (4 / (b - a) ^ 2) * (a + b - 2 * x) := by
  rfl

@[simp]
theorem genericBubbleDeriv_apply (a b x : ℝ) :
    genericBubbleDeriv a b x = (4 / (b - a) ^ 2) * (a + b - 2 * x) := by
  rfl

/-- Pointwise derivative `HasDerivAt (genericBubble a b) (genericBubbleDeriv a b x) x`. -/
theorem hasDerivAt_genericBubble (a b x : ℝ) :
    HasDerivAt (genericBubble a b) (genericBubbleDeriv a b x) x := by
  have hd1 : HasDerivAt (fun y : ℝ ↦ 4 / (b - a) ^ 2 * (y - a)) (4 / (b - a) ^ 2 * 1) x :=
    ((hasDerivAt_id x).sub_const a).const_mul _
  have hd2 : HasDerivAt (fun y : ℝ ↦ b - y) (-1) x := (hasDerivAt_id x).const_sub b
  exact (hd1.mul hd2).congr_deriv (by rw [genericBubbleDeriv_apply]; ring)

/-- Cell integral `∫_a^b B(x) dx = 2 (b - a) / 3` (`\label{eq:B-prop}`, `L909`). -/
theorem integral_genericBubble {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, genericBubble a b x = 2 * (b - a) / 3 := by
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  let F : ℝ → ℝ := fun x ↦
    (4 / (b - a) ^ 2) * ((x - a) ^ 2 * (b - a) / 2 - (x - a) ^ 3 / 3)
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt F (genericBubble a b x) x := fun x _ ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ y - a) 1 x := (hasDerivAt_id x).sub_const a
    have hp2 : HasDerivAt (fun y : ℝ ↦ (y - a) ^ 2 * (b - a) / 2) ((x - a) * (b - a)) x := by
      convert ((hd.pow 2).mul_const (b - a)).div_const 2 using 1; ring
    have hp3 : HasDerivAt (fun y : ℝ ↦ (y - a) ^ 3 / 3) ((x - a) ^ 2) x := by
      convert (hd.pow 3).div_const 3 using 1; ring
    convert (hp2.sub hp3).const_mul (4 / (b - a) ^ 2) using 1
    rw [genericBubble_apply]; ring
  have hint : IntervalIntegrable (genericBubble a b) volume a b :=
    (by unfold genericBubble; fun_prop : Continuous (genericBubble a b)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [F]; field_simp; ring

/-- Zero-mean derivative `∫_a^b B'(x) dx = 0` (`\label{eq:B-prop}`, `L910`). -/
theorem integral_genericBubbleDeriv (a b : ℝ) :
    ∫ x in a..b, genericBubbleDeriv a b x = 0 := by
  have hint : IntervalIntegrable (genericBubbleDeriv a b) volume a b :=
    (by unfold genericBubbleDeriv; fun_prop :
      Continuous (genericBubbleDeriv a b)).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ hasDerivAt_genericBubble a b x) hint]
  simp [genericBubble_apply]

/-- Dirichlet energy `∫_a^b (B'(x))² dx = 16 / (3 (b - a))` (`\label{eq:B-prop}`, `L911`). -/
theorem integral_genericBubbleDeriv_sq {a b : ℝ} (hab : a < b) :
    ∫ x in a..b, (genericBubbleDeriv a b x) ^ 2 = 16 / (3 * (b - a)) := by
  have hba : b - a ≠ 0 := (sub_pos.2 hab).ne'
  let G : ℝ → ℝ := fun x ↦ -(8 / (3 * (b - a) ^ 4)) * (a + b - 2 * x) ^ 3
  have hderiv : ∀ x ∈ uIcc a b, HasDerivAt G ((genericBubbleDeriv a b x) ^ 2) x := fun x _ ↦ by
    have hd : HasDerivAt (fun y : ℝ ↦ a + b - 2 * y) (-2) x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).const_sub (a + b)
    convert (hd.pow 3).const_mul (-(8 / (3 * (b - a) ^ 4))) using 1
    rw [genericBubbleDeriv_apply]; field_simp; ring
  have hint : IntervalIntegrable (fun x ↦ (genericBubbleDeriv a b x) ^ 2) volume a b :=
    (by unfold genericBubbleDeriv; fun_prop :
      Continuous fun x ↦ (genericBubbleDeriv a b x) ^ 2).intervalIntegrable a b
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp [G]; field_simp; ring

@[simp]
theorem bubbleFun_meshNode (n i m : ℕ) : bubbleFun n i (meshNode n m) = 0 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp [bubbleFun_apply]
  · rw [bubbleFun_apply]
    split_ifs with h
    · have him : i ≤ m := not_lt.1 fun hlt ↦ not_lt.2 h.1 (meshNode_strictMono hn_pos hlt)
      have hmi1 : m ≤ i + 1 := not_lt.1 fun hlt ↦ not_lt.2 h.2 (meshNode_strictMono hn_pos hlt)
      rcases eq_or_lt_of_le him with rfl | hlt
      · simp
      · have hmeq : m = i + 1 := by omega
        simp [hmeq]
    · rfl

@[simp]
theorem contRep_bubbleH10_meshNode (n : ℕ) (hn : 1 ≤ n) (i : Fin n) {m : ℕ} (hm : m ≤ n) :
    contRep (bubbleH10 n hn i) (meshNodeIcc n hn m hm) = 0 := by
  rw [contRep_bubbleH10, meshNodeIcc_coe, bubbleFun_meshNode]

/-- On open cell `(x_j, x_{j+1})`, `bubbleFun n i.1` equals `genericBubble` if `i = j` and `0`
otherwise. -/
theorem bubbleFun_eq_on_cell {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) {x : ℝ}
    (hx : x ∈ Ioo (meshNode n j.1) (meshNode n (j.1 + 1))) :
    bubbleFun n i.1 x =
      if i = j then genericBubble (meshNode n i.1) (meshNode n (i.1 + 1)) x else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.2 fun h ↦ absurd rfl h, bubbleFun_apply, genericBubble_apply,
      ite_eq_left_iff.2 fun h ↦ absurd ⟨hx.1.le, hx.2.le⟩ h, meshNode_succ_sub, meshStep_def]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hij, bubbleFun_apply]
    refine ite_eq_right_iff.2 fun h ↦ False.elim ?_
    rcases lt_or_gt_of_ne (fun heq ↦ hij (Fin.ext heq)) with hlt | hgt
    · linarith [hx.1, h.2, meshNode_mono n hlt]
    · linarith [hx.2, h.1, meshNode_mono n hgt]

/-- On open cell `(x_j, x_{j+1})`, `bubbleDerivFun n i.1` equals `genericBubbleDeriv` if `i = j`
and `0` otherwise. -/
theorem bubbleDerivFun_eq_on_cell {n : ℕ} (hn : 1 ≤ n) (i j : Fin n) {x : ℝ}
    (hx : x ∈ Ioo (meshNode n j.1) (meshNode n (j.1 + 1))) :
    bubbleDerivFun n i.1 x =
      if i = j then genericBubbleDeriv (meshNode n i.1) (meshNode n (i.1 + 1)) x else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.2 fun h ↦ absurd rfl h, bubbleDerivFun_apply, genericBubbleDeriv_apply,
      ite_eq_left_iff.2 fun h ↦ absurd ⟨hx.1, hx.2⟩ h, meshNode_succ_sub, meshStep_def]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hij, bubbleDerivFun_apply]
    refine ite_eq_right_iff.2 fun h ↦ False.elim ?_
    rcases lt_or_gt_of_ne (fun heq ↦ hij (Fin.ext heq)) with hlt | hgt
    · linarith [hx.1, h.2, meshNode_mono n hlt]
    · linarith [hx.2, h.1, meshNode_mono n hgt]

/-- Cell integral `∫_{x_j}^{x_{j+1}} B_i(x) dx = (2h / 3) δ_{ij}` (`\label{eq:B-prop}`). -/
theorem integral_bubbleH10_cell (n : ℕ) (hn : 1 ≤ n) (i j : Fin n) :
    ∫ x in meshNode n j.1..meshNode n (j.1 + 1),
      TauCeti.W1p.value (bubbleH10 n hn i : H1Unit) x =
      if i = j then 2 * meshStep n / 3 else 0 := by
  have hab : meshNode n j.1 < meshNode n (j.1 + 1) := meshNode_strictMono hn (Nat.lt_succ_self j.1)
  have hcongr : ∫ x in meshNode n j.1..meshNode n (j.1 + 1),
      TauCeti.W1p.value (bubbleH10 n hn i : H1Unit) x =
      ∫ x in meshNode n j.1..meshNode n (j.1 + 1),
        (if i = j then genericBubble (meshNode n i.1) (meshNode n (i.1 + 1)) x else 0) := by
    refine intervalIntegral_congr_ae_cell hn j ?_
    filter_upwards [value_bubbleH10_ae n hn i] with x hx hxj
    rw [hx, bubbleFun_eq_on_cell hn i j hxj]
  rw [hcongr]
  split_ifs with hij
  · subst hij; rw [integral_genericBubble hab, meshNode_succ_sub]
  · simp

/-- Full-interval integral `∫_0^1 B_i(x) dx = 2h / 3`. -/
theorem integral_bubbleH10 (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    ∫ x in (0 : ℝ)..1, TauCeti.W1p.value (bubbleH10 n hn i : H1Unit) x =
      2 * meshStep n / 3 := by
  rw [intervalIntegral_zero_one_eq_sum_cells
    (intervalIntegrable_value_zero_one (bubbleH10 n hn i)) n hn]
  simp [integral_bubbleH10_cell]

/-- Mutual orthogonality and `H¹₀` energy `(B_i', B_j') = (16 / (3h)) δ_{ij}` (`L911`, `L949`). -/
theorem dirichletInner_bubbleH10 (n : ℕ) (hn : 1 ≤ n) (i j : Fin n) :
    dirichletInner (bubbleH10 n hn i) (bubbleH10 n hn j) =
      if i = j then 16 / (3 * meshStep n) else 0 := by
  have hint := intervalIntegrable_l2_mul
    (TauCeti.W1p.gradient (bubbleH10 n hn i : H1Unit))
    (TauCeti.W1p.gradient (bubbleH10 n hn j : H1Unit))
  rw [dirichletInner_eq_integral, intervalIntegral_zero_one_eq_sum_cells hint n hn]
  have hcell : ∀ k : Fin n,
      ∫ x in meshNode n k.1..meshNode n (k.1 + 1),
        TauCeti.W1p.gradient (bubbleH10 n hn i : H1Unit) x *
          TauCeti.W1p.gradient (bubbleH10 n hn j : H1Unit) x =
      if i = k ∧ j = k then 16 / (3 * meshStep n) else 0 := fun k ↦ by
    have hab : meshNode n k.1 < meshNode n (k.1 + 1) :=
      meshNode_strictMono hn (Nat.lt_succ_self k.1)
    have hcongr : ∫ x in meshNode n k.1..meshNode n (k.1 + 1),
        TauCeti.W1p.gradient (bubbleH10 n hn i : H1Unit) x *
          TauCeti.W1p.gradient (bubbleH10 n hn j : H1Unit) x =
        ∫ x in meshNode n k.1..meshNode n (k.1 + 1),
          (if i = k then genericBubbleDeriv (meshNode n i.1) (meshNode n (i.1 + 1)) x else 0) *
            (if j = k then genericBubbleDeriv (meshNode n j.1) (meshNode n (j.1 + 1)) x
              else 0) := by
      refine intervalIntegral_congr_ae_cell hn k ?_
      filter_upwards [gradient_bubbleH10_ae n hn i, gradient_bubbleH10_ae n hn j] with x hi hj hx
      rw [hi, hj, bubbleDerivFun_eq_on_cell hn i k hx, bubbleDerivFun_eq_on_cell hn j k hx]
    rw [hcongr]
    by_cases hik : i = k
    · subst hik
      by_cases hjk : j = i
      · subst hjk
        simp only [and_self, ↓reduceIte, ← sq]
        rw [integral_genericBubbleDeriv_sq hab, meshNode_succ_sub]
      · simp [hjk]
    · simp [hik]
  simp_rw [hcell]
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right_iff.2 fun h ↦ absurd h hij]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    split_ifs with h
    · exact absurd (h.1.trans h.2.symm) hij
    · rfl

/-- Squared `H¹₀` seminorm `|B_i|² = 16 / (3h)` (`\label{eq:B-prop}`, `L911`). -/
theorem dirichletSeminorm_bubbleH10_sq (n : ℕ) (hn : 1 ≤ n) (i : Fin n) :
    dirichletSeminorm (bubbleH10 n hn i) ^ 2 = 16 / (3 * meshStep n) := by
  rw [← dirichletInner_self_eq_sq, dirichletInner_bubbleH10]
  simp

/-- Total bubble sum `∑_{i=0}^{n-1} B_i ∈ H¹₀(0, 1)` (`L937`, `L1012`). -/
def bubbleSumH10 (n : ℕ) (hn : 1 ≤ n) : H10Unit :=
  ∑ i : Fin n, bubbleH10 n hn i

theorem bubbleSumH10_def (n : ℕ) (hn : 1 ≤ n) :
    bubbleSumH10 n hn = ∑ i : Fin n, bubbleH10 n hn i := by
  rfl

/-- Almost-everywhere pointwise expansion of `bubbleSumH10 n hn` on `(0, 1)`. -/
theorem value_bubbleSumH10_ae {n : ℕ} (hn : 1 ≤ n) :
    (TauCeti.W1p.value (bubbleSumH10 n hn : H1Unit) : ℝ → ℝ)
      =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun x ↦ ∑ i : Fin n, TauCeti.W1p.value (bubbleH10 n hn i : H1Unit) x := by
  have hval : TauCeti.W1p.value (bubbleSumH10 n hn : H1Unit) =
      ∑ i : Fin n, (1 : ℝ) • TauCeti.W1p.value (bubbleH10 n hn i : H1Unit) := by
    rw [bubbleSumH10_def]
    simp_rw [← TauCeti.W1p0.valueL_apply, one_smul]
    exact map_sum _ _ _
  rw [hval]
  simpa using coeFn_sum_smul_l2Unit Finset.univ (fun _ : Fin n ↦ (1 : ℝ))
    (fun i ↦ TauCeti.W1p.value (bubbleH10 n hn i : H1Unit))

/-- Total integral `∫₀¹ (∑_{i=0}^{n-1} B_i) = 2 / 3` (`L1012`). -/
theorem integral_bubbleSumH10 (n : ℕ) (hn : 1 ≤ n) :
    ∫ x in (0 : ℝ)..1, TauCeti.W1p.value (bubbleSumH10 n hn : H1Unit) x = (2 / 3 : ℝ) := by
  rw [intervalIntegral_congr_ae_Ioo (value_bubbleSumH10_ae hn),
    intervalIntegral_finset_sum Finset.univ fun i _ ↦
      intervalIntegrable_value_zero_one (bubbleH10 n hn i)]
  simp_rw [integral_bubbleH10 n hn]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, meshStep_def]
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  field_simp

end Papers.arxiv_2402_03314

end
