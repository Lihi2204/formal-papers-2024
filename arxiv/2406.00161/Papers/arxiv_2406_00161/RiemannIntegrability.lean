module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanpeng Gao, Shengda Liu, Yu-Zhe Liu,
   Yucheng Wang, "Normed modules and The Stieltjes integrations of functions defined on
   finite-dimensional algebras", arXiv:2406.00161v1, https://arxiv.org/abs/2406.00161. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00161.RiemannStieltjes

/-!
# Riemann Integrability, Darboux–Lebesgue Equivalence, and Dyadic Juxtaposition on `[0, 1]`

Riemann integrability, Darboux–Lebesgue equivalence, and dyadic juxtaposition closure on `[0, 1]`
supporting Section 4.4 (`app:Lint and Rint`) of Gao, Liu, Liu, and Wang (`arXiv:2406.00161v1`):

* `Papers.«arxiv-2406.00161».RiemannIntegrableOn01`: predicate for Riemann-integrable functions
  on `[0, 1]`, together with uniqueness `riemannIntegral01_unique` and uniform boundedness
  `bdd_of_riemannIntegrableOn01`.
* `Papers.«arxiv-2406.00161».intervalIntegrable_and_integral_eq_of_riemannIntegrableOn01`,
  `Papers.«arxiv-2406.00161».integrableOn_and_integral_eq_of_riemannIntegrableOn01`:
  Darboux–Lebesgue theorem proving that every Riemann-integrable function on `[0, 1]` is Lebesgue
  integrable on `[0, 1]` with Lebesgue integral equal to its Riemann integral.
* `Papers.«arxiv-2406.00161».juxtapose01`,
  `Papers.«arxiv-2406.00161».hasRiemannStieltjesIntegral_juxtapose`,
  `Papers.«arxiv-2406.00161».riemannIntegrableOn01_juxtapose`: 1-dimensional dyadic juxtaposition
  at `1 / 2` and closure of Riemann-integrable functions under juxtaposition with integral
  `(v₀ + v₁) / 2`.

All paper-specific definitions and theorems are placed in `namespace Papers.«arxiv-2406.00161»`.
-/

@[expose] public section

namespace Papers.arxiv_2406_00161

open scoped CategoryTheory NNReal ENNReal MeasureTheory BigOperators
open MeasureTheory MeasureTheory.Measure Set Filter Topology

section RiemannIntegrableSubspace

private theorem le_finset_fold_max₀ {α : Type*} (s : Finset α) (f : α → ℝ)
    {x : α} (hx : x ∈ s) : f x ≤ s.fold max 0 f := by
  classical
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.notMem_empty x hx)
  | insert y s hy ih =>
    rw [Finset.fold_insert hy]
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact le_max_left _ _
    · exact (ih hxs).trans (le_max_right _ _)

/-- Predicate asserting that `F : ℝ → ℝ` is Riemann-integrable on `[0, 1]`, i.e., its Riemann
sums `riemannStieltjesSum P F id` converge as `partitionMesh P → 0` (`Section 4.4`). -/
def RiemannIntegrableOn01 (F : ℝ → ℝ) : Prop :=
  ∃ val : ℝ, HasRiemannStieltjesIntegral F id 0 1 val

theorem riemannIntegral01_unique {F : ℝ → ℝ} {v₁ v₂ : ℝ}
    (h₁ : HasRiemannStieltjesIntegral F id 0 1 v₁)
    (h₂ : HasRiemannStieltjesIntegral F id 0 1 v₂) : v₁ = v₂ :=
  hasRiemannStieltjesIntegral_unique zero_le_one h₁ h₂

/-- Every Riemann-integrable function on `[0, 1]` is bounded on `[0, 1]`. -/
theorem bdd_of_riemannIntegrableOn01 {F : ℝ → ℝ} (hF : RiemannIntegrableOn01 F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ Icc (0 : ℝ) 1, |F x| ≤ C := by
  rcases hF with ⟨val, hval⟩
  obtain ⟨δ, hδ, hP⟩ := hval 1 zero_lt_one
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h0
    rw [Nat.eq_zero_of_not_pos h0, Nat.cast_zero] at hN
    linarith [div_nonneg zero_le_one hδ.le]
  let P₀ := uniformPartition 0 1 zero_le_one N hN_pos
  have hlt1 : (1 : ℝ) < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
  have hmesh₀ : partitionMesh P₀ < δ :=
    (partitionMesh_uniformPartition zero_le_one N hN_pos).trans_lt
      (by rw [sub_zero, div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]; linarith)
  let B₀ : ℝ := Finset.univ.fold max 0 fun i : Fin P₀.n ↦ |F (P₀.tags i)|
  have hB₀_nn : 0 ≤ B₀ :=
    (abs_nonneg (F (P₀.tags (⟨0, hN_pos⟩ : Fin P₀.n)))).trans
      (le_finset_fold_max₀ Finset.univ (fun i : Fin P₀.n ↦ |F (P₀.tags i)|)
        (Finset.mem_univ (⟨0, hN_pos⟩ : Fin P₀.n)))
  refine ⟨B₀ + (N : ℝ) * (|riemannStieltjesSum P₀ F id - val| + 1), by positivity, fun x hx ↦ ?_⟩
  have hx_cov : ∃ i : Fin P₀.n, P₀.pts i.castSucc ≤ x ∧ x ≤ P₀.pts i.succ := by
    rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
    · exact ⟨⟨0, hN_pos⟩, P₀.left_eq.le, P₀.pts_ge_left (⟨0, hN_pos⟩ : Fin P₀.n).succ⟩
    · obtain ⟨i, hi1, hi2⟩ := (P₀.mem_iUnion_Ioc).mp ⟨hx_pos, hx.2⟩
      exact ⟨i, hi1.le, hi2⟩
  rcases hx_cov with ⟨i₀, hi₀L, hi₀R⟩
  let Px : TaggedPartition 0 1 :=
    { n := P₀.n, pts := P₀.pts, tags := Function.update P₀.tags i₀ x,
      left_eq := P₀.left_eq, right_eq := P₀.right_eq, pts_mono := P₀.pts_mono,
      tag_ge := fun i ↦ by
        rcases eq_or_ne i i₀ with rfl | hne
        · simpa using hi₀L
        · simp [hne, P₀.tag_ge i],
      tag_le := fun i ↦ by
        rcases eq_or_ne i i₀ with rfl | hne
        · simpa using hi₀R
        · simp [hne, P₀.tag_le i] }
  have hPx_sum : riemannStieltjesSum Px F id - riemannStieltjesSum P₀ F id =
      (F x - F (P₀.tags i₀)) * (1 / (N : ℝ)) := by
    change (∑ i : Fin P₀.n, F (Px.tags i) * (P₀.pts i.succ - P₀.pts i.castSucc)) -
      (∑ i : Fin P₀.n, F (P₀.tags i) * (P₀.pts i.succ - P₀.pts i.castSucc)) = _
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i₀]
    · have hlen : P₀.pts i₀.succ - P₀.pts i₀.castSucc = 1 / (N : ℝ) := by
        have hsub := uniformPartition_subinterval zero_le_one N hN_pos i₀
        rw [sub_zero] at hsub
        exact hsub
      simp [Px, hlen, sub_mul]
    · exact fun i _ hne ↦ by simp [Px, hne]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ i₀))
  have hPx_lt : |riemannStieltjesSum Px F id - val| < 1 := hP Px hmesh₀
  have hFx_mul : |F x - F (P₀.tags i₀)| * (1 / (N : ℝ)) ≤
      |riemannStieltjesSum P₀ F id - val| + 1 := by
    rw [← abs_of_nonneg (by positivity : 0 ≤ (1 / (N : ℝ))), ← abs_mul, ← hPx_sum]
    have htri : |riemannStieltjesSum Px F id - riemannStieltjesSum P₀ F id| ≤
        |riemannStieltjesSum Px F id - val| + |riemannStieltjesSum P₀ F id - val| := by
      rw [abs_sub_comm (riemannStieltjesSum P₀ F id) val]
      exact (congrArg abs (by ring)).trans_le (abs_add_le _ _)
    linarith
  have hFx_sub : |F x - F (P₀.tags i₀)| ≤
      (N : ℝ) * (|riemannStieltjesSum P₀ F id - val| + 1) := by
    have hN' : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN_pos.ne'
    calc
      |F x - F (P₀.tags i₀)|
          = (N : ℝ) * (|F x - F (P₀.tags i₀)| * (1 / (N : ℝ))) := by field_simp
      _ ≤ (N : ℝ) * (|riemannStieltjesSum P₀ F id - val| + 1) :=
          mul_le_mul_of_nonneg_left hFx_mul (Nat.cast_nonneg N)
  have hTag_le : |F (P₀.tags i₀)| ≤ B₀ :=
    le_finset_fold_max₀ Finset.univ (fun i : Fin P₀.n ↦ |F (P₀.tags i)|) (Finset.mem_univ i₀)
  calc
    |F x| = |F (P₀.tags i₀) + (F x - F (P₀.tags i₀))| := by ring_nf
    _ ≤ |F (P₀.tags i₀)| + |F x - F (P₀.tags i₀)| := abs_add_le _ _
    _ ≤ B₀ + (N : ℝ) * (|riemannStieltjesSum P₀ F id - val| + 1) := add_le_add hTag_le hFx_sub

private noncomputable def darbouxNodeVal (F : ℝ → ℝ) (upper : Bool) (k : ℕ)
    (j : Fin (2 ^ k)) : ℝ :=
  if upper then sSup (F '' Icc ((j.1 : ℝ) / (2 ^ k : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)))
  else sInf (F '' Icc ((j.1 : ℝ) / (2 ^ k : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)))

private noncomputable def darbouxStep (F : ℝ → ℝ) (upper : Bool) (k : ℕ) (x : ℝ) : ℝ :=
  ∑ j : Fin (2 ^ k),
    (Ioc ((j.1 : ℝ) / (2 ^ k : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ))).indicator
      (fun _ ↦ darbouxNodeVal F upper k j) x

private theorem measurable_darbouxStep (F : ℝ → ℝ) (upper : Bool) (k : ℕ) :
    Measurable (darbouxStep F upper k) :=
  Finset.measurable_sum Finset.univ fun _ _ ↦ measurable_const.indicator measurableSet_Ioc

private theorem integral_darbouxStep (F : ℝ → ℝ) (upper : Bool) (k : ℕ) :
    ∫ x in Ioc (0 : ℝ) 1, darbouxStep F upper k x =
      ∑ j : Fin (2 ^ k), darbouxNodeVal F upper k j * (1 / (2 ^ k : ℝ)) := by
  dsimp only [darbouxStep]
  rw [integral_finsetSum Finset.univ fun _ _ ↦ (integrable_const _).indicator measurableSet_Ioc]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have h2k_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hsub : Ioc ((j.1 : ℝ) / (2 ^ k : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) ⊆
      Ioc (0 : ℝ) 1 := fun x ⟨hx1, hx2⟩ ↦
    ⟨lt_of_le_of_lt (by positivity) hx1,
      hx2.trans ((div_le_one h2k_pos).mpr (by exact_mod_cast j.2))⟩
  rw [integral_indicator_const _ measurableSet_Ioc, Measure.real,
    Measure.restrict_apply measurableSet_Ioc, inter_eq_self_of_subset_left hsub, Real.volume_Ioc]
  have hlen : (((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ) - (j.1 : ℝ) / (2 ^ k : ℝ)) =
      1 / (2 ^ k : ℝ) := by push_cast; ring
  rw [hlen, ENNReal.toReal_ofReal (by positivity), smul_eq_mul, mul_comm]

private theorem exists_dyadic_cell (k : ℕ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    ∃! j : Fin (2 ^ k),
      x ∈ Ioc ((j.1 : ℝ) / (2 ^ k : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) := by
  have h2k_pos : 0 < 2 ^ k := by positivity
  let P := uniformPartition 0 1 zero_le_one (2 ^ k) h2k_pos
  have hP_pts : ∀ i : Fin (2 ^ k + 1), P.pts i = (i.1 : ℝ) / (2 ^ k : ℝ) :=
    fun i ↦ by simp [P, uniformPartition_pts]
  obtain ⟨j, hj⟩ := (P.mem_iUnion_Ioc).mp hx
  refine ⟨j, ?_, fun j' hj' ↦ ?_⟩
  · rwa [hP_pts j.castSucc, hP_pts j.succ] at hj
  · by_contra hne
    have hj'_mem : x ∈ Ioc (P.pts j'.castSucc) (P.pts j'.succ) := by
      rwa [hP_pts j'.castSucc, hP_pts j'.succ]
    exact Set.disjoint_left.mp (P.pairwise_disjoint_Ioc hne) hj'_mem hj

private theorem darbouxStep_apply_of_mem {F : ℝ → ℝ} {upper : Bool} {k : ℕ}
    {j : Fin (2 ^ k)} {x : ℝ}
    (hx : x ∈ Ioc ((j.1 : ℝ) / (2 ^ k : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ))) :
    darbouxStep F upper k x = darbouxNodeVal F upper k j := by
  dsimp only [darbouxStep]
  rw [Finset.sum_eq_single j]
  · exact indicator_of_mem hx _
  · intro j' _ hne
    refine indicator_of_notMem (fun hx' ↦ ?_) _
    have hx0 : x ∈ Ioc (0 : ℝ) 1 := ⟨lt_of_le_of_lt (by positivity) hx.1, hx.2.trans <|
      (div_le_one (by positivity : (0 : ℝ) < (2 ^ k : ℝ))).mpr (by exact_mod_cast j.2)⟩
    exact hne ((exists_dyadic_cell k hx0).unique hx hx').symm
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ j))

private theorem darbouxStep_bounds {F : ℝ → ℝ} {C : ℝ}
    (hBdd : ∀ z ∈ Icc (0 : ℝ) 1, |F z| ≤ C) (k : ℕ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    -C ≤ darbouxStep F false k x ∧ darbouxStep F false k x ≤ F x ∧
      F x ≤ darbouxStep F true k x ∧ darbouxStep F true k x ≤ C := by
  obtain ⟨j, hj, _⟩ := exists_dyadic_cell k hx
  rw [darbouxStep_apply_of_mem hj, darbouxStep_apply_of_mem hj]
  have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hIcc_sub : Icc ((j.1 : ℝ) / (2 ^ k : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) ⊆
      Icc (0 : ℝ) 1 := fun z ⟨hz1, hz2⟩ ↦
    ⟨le_trans (by positivity) hz1, hz2.trans ((div_le_one h2k).mpr (by exact_mod_cast j.2))⟩
  have hBddAbove : BddAbove (F ''
      Icc ((j.1 : ℝ) / (2 ^ k : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ))) :=
    ⟨C, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.mp (hBdd z (hIcc_sub hz))).2⟩
  have hBddBelow : BddBelow (F ''
      Icc ((j.1 : ℝ) / (2 ^ k : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ))) :=
    ⟨-C, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.mp (hBdd z (hIcc_sub hz))).1⟩
  have hne : (F '' Icc ((j.1 : ℝ) / (2 ^ k : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ))).Nonempty :=
    ⟨F x, x, ⟨hj.1.le, hj.2⟩, rfl⟩
  have hx_mem : F x ∈ F '' Icc ((j.1 : ℝ) / (2 ^ k : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) :=
    ⟨x, ⟨hj.1.le, hj.2⟩, rfl⟩
  dsimp only [darbouxNodeVal]
  simp only [↓reduceIte, Bool.false_eq_true]
  refine ⟨le_csInf hne ?_, csInf_le hBddBelow hx_mem, le_csSup hBddAbove hx_mem, csSup_le hne ?_⟩
  · rintro _ ⟨z, hz, rfl⟩; exact (abs_le.mp (hBdd z (hIcc_sub hz))).1
  · rintro _ ⟨z, hz, rfl⟩; exact (abs_le.mp (hBdd z (hIcc_sub hz))).2

private theorem darbouxStep_monotone {F : ℝ → ℝ} {C : ℝ}
    (hBdd : ∀ z ∈ Icc (0 : ℝ) 1, |F z| ≤ C) (k : ℕ) {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    darbouxStep F true (k + 1) x ≤ darbouxStep F true k x ∧
      darbouxStep F false k x ≤ darbouxStep F false (k + 1) x := by
  obtain ⟨j₁, hj₁, _⟩ := exists_dyadic_cell (k + 1) hx
  have hj0_lt : j₁.val / 2 < 2 ^ k := by
    have hlt := j₁.isLt
    have hpow2 : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    omega
  let j₀ : Fin (2 ^ k) := ⟨j₁.val / 2, hj0_lt⟩
  have hpow : (2 ^ (k + 1) : ℝ) = (2 ^ k : ℝ) * 2 := by rw [pow_succ]
  have hL : (j₀.1 : ℝ) / (2 ^ k : ℝ) ≤ (j₁.1 : ℝ) / (2 ^ (k + 1) : ℝ) := by
    have hdiv : (2 : ℝ) * (j₀.1 : ℝ) ≤ (j₁.1 : ℝ) := by exact_mod_cast Nat.mul_div_le j₁.1 2
    rw [div_le_div_iff₀ (by positivity) (by positivity), hpow]
    calc
      (j₀.1 : ℝ) * ((2 ^ k : ℝ) * 2) = (2 * (j₀.1 : ℝ)) * (2 ^ k : ℝ) := by ring
      _ ≤ (j₁.1 : ℝ) * (2 ^ k : ℝ) := mul_le_mul_of_nonneg_right hdiv (by positivity)
  have hsub : Icc ((j₁.1 : ℝ) / (2 ^ (k + 1) : ℝ)) (((j₁.1 + 1 : ℕ) : ℝ) / (2 ^ (k + 1) : ℝ)) ⊆
      Icc ((j₀.1 : ℝ) / (2 ^ k : ℝ)) (((j₀.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) := by
    have hR : ((j₁.1 + 1 : ℕ) : ℝ) / (2 ^ (k + 1) : ℝ) ≤
        ((j₀.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ) := by
      have hdiv : ((j₁.1 + 1 : ℕ) : ℝ) ≤ 2 * ((j₀.1 + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : j₁.1 + 1 ≤ 2 * (j₁.1 / 2 + 1))
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc
        ((j₁.1 + 1 : ℕ) : ℝ) * (2 ^ k : ℝ)
            ≤ (2 * ((j₀.1 + 1 : ℕ) : ℝ)) * (2 ^ k : ℝ) :=
              mul_le_mul_of_nonneg_right hdiv (by positivity)
        _ = ((j₀.1 + 1 : ℕ) : ℝ) * ((2 ^ k : ℝ) * 2) := by ring
        _ = ((j₀.1 + 1 : ℕ) : ℝ) * (2 ^ (k + 1) : ℝ) := by rw [← hpow]
    intro z ⟨hz1, hz2⟩
    exact ⟨hL.trans hz1, hz2.trans hR⟩
  have hj₀ : x ∈ Ioc ((j₀.1 : ℝ) / (2 ^ k : ℝ)) (((j₀.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) :=
    ⟨hL.trans_lt hj₁.1, (hsub ⟨hj₁.1.le, hj₁.2⟩).2⟩
  rw [darbouxStep_apply_of_mem hj₁, darbouxStep_apply_of_mem hj₀,
    darbouxStep_apply_of_mem hj₁, darbouxStep_apply_of_mem hj₀]
  have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hIcc_sub : Icc ((j₀.1 : ℝ) / (2 ^ k : ℝ)) (((j₀.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) ⊆
      Icc (0 : ℝ) 1 := by
    intro z ⟨hz1, hz2⟩
    exact ⟨le_trans (by positivity) hz1, hz2.trans ((div_le_one h2k).mpr (by exact_mod_cast j₀.2))⟩
  have hBddAbove : BddAbove (F ''
      Icc ((j₀.1 : ℝ) / (2 ^ k : ℝ)) (((j₀.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ))) :=
    ⟨C, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.mp (hBdd z (hIcc_sub hz))).2⟩
  have hBddBelow : BddBelow (F ''
      Icc ((j₀.1 : ℝ) / (2 ^ k : ℝ)) (((j₀.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ))) :=
    ⟨-C, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.mp (hBdd z (hIcc_sub hz))).1⟩
  have hne₁ : (F '' Icc ((j₁.1 : ℝ) / (2 ^ (k + 1) : ℝ))
      (((j₁.1 + 1 : ℕ) : ℝ) / (2 ^ (k + 1) : ℝ))).Nonempty :=
    ⟨F x, x, ⟨hj₁.1.le, hj₁.2⟩, rfl⟩
  dsimp only [darbouxNodeVal]
  simp only [↓reduceIte, Bool.false_eq_true]
  exact ⟨csSup_le_csSup hBddAbove hne₁ (image_mono hsub),
    csInf_le_csInf hBddBelow hne₁ (image_mono hsub)⟩

private theorem integral_darbouxStep_approx {F : ℝ → ℝ} {C : ℝ}
    (hBdd : ∀ z ∈ Icc (0 : ℝ) 1, |F z| ≤ C) (k : ℕ) {η : ℝ} (hη : 0 < η) :
    (∃ P : TaggedPartition 0 1, P.n = 2 ^ k ∧
      (∀ i : Fin P.n, P.pts i.succ - P.pts i.castSucc = 1 / (2 ^ k : ℝ)) ∧
      (∫ x in Ioc (0 : ℝ) 1, darbouxStep F true k x) - η ≤ riemannStieltjesSum P F id ∧
      riemannStieltjesSum P F id ≤ ∫ x in Ioc (0 : ℝ) 1, darbouxStep F true k x) ∧
    (∃ P : TaggedPartition 0 1, P.n = 2 ^ k ∧
      (∀ i : Fin P.n, P.pts i.succ - P.pts i.castSucc = 1 / (2 ^ k : ℝ)) ∧
      ∫ x in Ioc (0 : ℝ) 1, darbouxStep F false k x ≤ riemannStieltjesSum P F id ∧
      riemannStieltjesSum P F id ≤ (∫ x in Ioc (0 : ℝ) 1, darbouxStep F false k x) + η) := by
  have h2k_pos : 0 < 2 ^ k := by positivity
  have h2k : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  let P₀ := uniformPartition 0 1 zero_le_one (2 ^ k) h2k_pos
  have hsub_le : ∀ j : Fin (2 ^ k),
      (j.1 : ℝ) / (2 ^ k : ℝ) ≤ ((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ) := fun j ↦
    div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j.1) h2k.le
  have hIcc_sub : ∀ j : Fin (2 ^ k),
      Icc ((j.1 : ℝ) / (2 ^ k : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) ⊆ Icc (0 : ℝ) 1 := by
    intro j z ⟨hz1, hz2⟩
    exact ⟨le_trans (by positivity) hz1, hz2.trans ((div_le_one h2k).mpr (by exact_mod_cast j.2))⟩
  have hne : ∀ j : Fin (2 ^ k),
      (F '' Icc ((j.1 : ℝ) / (2 ^ k : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ))).Nonempty := by
    intro j
    exact ⟨F ((j.1 : ℝ) / (2 ^ k : ℝ)), (j.1 : ℝ) / (2 ^ k : ℝ), ⟨le_rfl, hsub_le j⟩, rfl⟩
  have hBddA : ∀ j : Fin (2 ^ k),
      BddAbove (F '' Icc ((j.1 : ℝ) / (2 ^ k : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ))) :=
    fun j ↦ ⟨C, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.mp (hBdd z (hIcc_sub j hz))).2⟩
  have hBddB : ∀ j : Fin (2 ^ k),
      BddBelow (F '' Icc ((j.1 : ℝ) / (2 ^ k : ℝ)) (((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ))) :=
    fun j ↦ ⟨-C, by rintro _ ⟨z, hz, rfl⟩; exact (abs_le.mp (hBdd z (hIcc_sub j hz))).1⟩
  have hExU : ∀ j : Fin (2 ^ k), ∃ t ∈ Icc ((j.1 : ℝ) / (2 ^ k : ℝ))
      (((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)), darbouxNodeVal F true k j - η < F t := by
    intro j
    rcases (lt_csSup_iff (hBddA j) (hne j)).mp (sub_lt_self _ hη) with ⟨_, ⟨t, ht, rfl⟩, hlt⟩
    exact ⟨t, ht, hlt⟩
  have hExL : ∀ j : Fin (2 ^ k), ∃ t ∈ Icc ((j.1 : ℝ) / (2 ^ k : ℝ))
      (((j.1 + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)), F t < darbouxNodeVal F false k j + η := by
    intro j
    rcases (csInf_lt_iff (hBddB j) (hne j)).mp (lt_add_of_pos_right _ hη) with
      ⟨_, ⟨t, ht, rfl⟩, hlt⟩
    exact ⟨t, ht, hlt⟩
  choose tU htU_mem htU_gt using hExU
  choose tL htL_mem htL_lt using hExL
  let PU : TaggedPartition 0 1 :=
    { n := 2 ^ k, pts := P₀.pts, tags := tU,
      left_eq := P₀.left_eq, right_eq := P₀.right_eq, pts_mono := P₀.pts_mono,
      tag_ge := fun j ↦ by simpa [P₀, uniformPartition_pts] using (htU_mem j).1,
      tag_le := fun j ↦ by simpa [P₀, uniformPartition_pts] using (htU_mem j).2 }
  let PL : TaggedPartition 0 1 :=
    { n := 2 ^ k, pts := P₀.pts, tags := tL,
      left_eq := P₀.left_eq, right_eq := P₀.right_eq, pts_mono := P₀.pts_mono,
      tag_ge := fun j ↦ by simpa [P₀, uniformPartition_pts] using (htL_mem j).1,
      tag_le := fun j ↦ by simpa [P₀, uniformPartition_pts] using (htL_mem j).2 }
  have hsum_w : (∑ _j : Fin (2 ^ k), (1 / (2 ^ k : ℝ))) = 1 := by
    rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact mul_one_div_cancel (by positivity)
  have hlen0 : ∀ j : Fin (2 ^ k),
      P₀.pts j.succ - P₀.pts j.castSucc = 1 / (2 ^ k : ℝ) := fun j ↦ by
    simpa only [P₀, sub_zero, Nat.cast_pow, Nat.cast_ofNat] using
      uniformPartition_subinterval zero_le_one (2 ^ k) h2k_pos j
  have hSU : riemannStieltjesSum PU F id = ∑ j : Fin (2 ^ k), F (tU j) * (1 / (2 ^ k : ℝ)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      change F (tU j) * (P₀.pts j.succ - P₀.pts j.castSucc) = _; rw [hlen0 j]
  have hSL : riemannStieltjesSum PL F id = ∑ j : Fin (2 ^ k), F (tL j) * (1 / (2 ^ k : ℝ)) :=
    Finset.sum_congr rfl fun j _ ↦ by
      change F (tL j) * (P₀.pts j.succ - P₀.pts j.castSucc) = _; rw [hlen0 j]
  have hintU := integral_darbouxStep F true k
  have hintL := integral_darbouxStep F false k
  refine ⟨⟨PU, rfl, hlen0, ?_, ?_⟩, ⟨PL, rfl, hlen0, ?_, ?_⟩⟩
  · rw [hintU, hSU]
    have hsum1 : ∑ j : Fin (2 ^ k), (darbouxNodeVal F true k j - η) * (1 / (2 ^ k : ℝ)) =
        (∑ j : Fin (2 ^ k), darbouxNodeVal F true k j * (1 / (2 ^ k : ℝ))) - η := by
      simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_w, mul_one]
    rw [← hsum1]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (htU_gt j).le (by positivity)
  · rw [hintU, hSU]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (le_csSup (hBddA j) ⟨tU j, htU_mem j, rfl⟩) (by positivity)
  · rw [hintL, hSL]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (csInf_le (hBddB j) ⟨tL j, htL_mem j, rfl⟩) (by positivity)
  · rw [hintL, hSL]
    have hsum1 : ∑ j : Fin (2 ^ k), (darbouxNodeVal F false k j + η) * (1 / (2 ^ k : ℝ)) =
        (∑ j : Fin (2 ^ k), darbouxNodeVal F false k j * (1 / (2 ^ k : ℝ))) + η := by
      simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_w, mul_one]
    rw [← hsum1]
    exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (htL_lt j).le (by positivity)

/-- **Section 4.4**: Every Riemann-integrable function `F` on `[0, 1]` (`RiemannIntegrableOn01 F`)
is Lebesgue interval-integrable on `[0, 1]`, and its Lebesgue integral $\int_0^1 F(x)\,dx$ agrees
with its Riemann integral `val`. -/
theorem intervalIntegrable_and_integral_eq_of_riemannIntegrableOn01 {F : ℝ → ℝ} {val : ℝ}
    (hval : HasRiemannStieltjesIntegral F id 0 1 val) :
    IntervalIntegrable F volume 0 1 ∧ (∫ x in (0 : ℝ)..1, F x) = val := by
  obtain ⟨C, _, hBdd⟩ := bdd_of_riemannIntegrableOn01 ⟨val, hval⟩
  let μ : Measure ℝ := volume.restrict (Ioc 0 1)
  have hμ_fin : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  let uLim : ℝ → ℝ := fun x ↦ ⨅ k : ℕ, darbouxStep F true k x
  let lLim : ℝ → ℝ := fun x ↦ ⨆ k : ℕ, darbouxStep F false k x
  have huLim_meas : Measurable uLim := Measurable.iInf fun k ↦ measurable_darbouxStep F true k
  have hlLim_meas : Measurable lLim := Measurable.iSup fun k ↦ measurable_darbouxStep F false k
  have hbddBelow_u : ∀ {x : ℝ}, x ∈ Ioc (0 : ℝ) 1 →
      BddBelow (Set.range fun k : ℕ ↦ darbouxStep F true k x) := fun hx ↦
    ⟨-C, by rintro _ ⟨k, rfl⟩; obtain ⟨h1, h2, h3, _⟩ := darbouxStep_bounds hBdd k hx; linarith⟩
  have hbddAbove_l : ∀ {x : ℝ}, x ∈ Ioc (0 : ℝ) 1 →
      BddAbove (Set.range fun k : ℕ ↦ darbouxStep F false k x) := fun hx ↦
    ⟨C, by rintro _ ⟨k, rfl⟩; obtain ⟨_, h2, h3, h4⟩ := darbouxStep_bounds hBdd k hx; linarith⟩
  have huLim_bound : ∀ {x : ℝ}, x ∈ Ioc (0 : ℝ) 1 → ‖uLim x‖ ≤ C := fun hx ↦ by
    obtain ⟨_, _, _, h4⟩ := darbouxStep_bounds hBdd 0 hx
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_ciInf fun k ↦ (darbouxStep_bounds hBdd k hx).1.trans
      ((darbouxStep_bounds hBdd k hx).2.1.trans (darbouxStep_bounds hBdd k hx).2.2.1),
      (ciInf_le (hbddBelow_u hx) 0).trans h4⟩
  have hlLim_bound : ∀ {x : ℝ}, x ∈ Ioc (0 : ℝ) 1 → ‖lLim x‖ ≤ C := fun hx ↦ by
    obtain ⟨h1, _, _, _⟩ := darbouxStep_bounds hBdd 0 hx
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨h1.trans (le_ciSup (hbddAbove_l hx) 0),
      ciSup_le fun k ↦ (darbouxStep_bounds hBdd k hx).2.1.trans
        ((darbouxStep_bounds hBdd k hx).2.2.1.trans (darbouxStep_bounds hBdd k hx).2.2.2)⟩
  have huLim_int : Integrable uLim μ :=
    Integrable.of_bound huLim_meas.aestronglyMeasurable C
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hx ↦ huLim_bound hx)
  have hlLim_int : Integrable lLim μ :=
    Integrable.of_bound hlLim_meas.aestronglyMeasurable C
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ hx ↦ hlLim_bound hx)
  have hu_tendsto_ae :
      ∀ᵐ x ∂μ, Tendsto (fun k : ℕ ↦ darbouxStep F true k x) atTop (nhds (uLim x)) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun _ hx ↦
      tendsto_atTop_ciInf (antitone_nat_of_succ_le fun k ↦ (darbouxStep_monotone hBdd k hx).1)
        (hbddBelow_u hx)
  have hl_tendsto_ae :
      ∀ᵐ x ∂μ, Tendsto (fun k : ℕ ↦ darbouxStep F false k x) atTop (nhds (lLim x)) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun _ hx ↦
      tendsto_atTop_ciSup (monotone_nat_of_le_succ fun k ↦ (darbouxStep_monotone hBdd k hx).2)
        (hbddAbove_l hx)
  have hu_int_tendsto :
      Tendsto (fun k : ℕ ↦ ∫ x, darbouxStep F true k x ∂μ) atTop (nhds (∫ x, uLim x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun k ↦ (measurable_darbouxStep F true k).aestronglyMeasurable) (integrable_const C)
      (fun k ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun _ hx ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := darbouxStep_bounds hBdd k hx
        exact Real.norm_eq_abs _ ▸ abs_le.mpr ⟨h1.trans (h2.trans h3), h4⟩) hu_tendsto_ae
  have hl_int_tendsto :
      Tendsto (fun k : ℕ ↦ ∫ x, darbouxStep F false k x ∂μ) atTop (nhds (∫ x, lLim x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ C)
      (fun k ↦ (measurable_darbouxStep F false k).aestronglyMeasurable) (integrable_const C)
      (fun k ↦ ae_restrict_of_forall_mem measurableSet_Ioc fun _ hx ↦ by
        obtain ⟨h1, h2, h3, h4⟩ := darbouxStep_bounds hBdd k hx
        exact Real.norm_eq_abs _ ▸ abs_le.mpr ⟨h1, h2.trans (h3.trans h4)⟩) hl_tendsto_ae
  have hstep_val : ∀ upper : Bool,
      Tendsto (fun k : ℕ ↦ ∫ x, darbouxStep F upper k x ∂μ) atTop (nhds val) := fun upper ↦ by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ, hP⟩ := hval (ε / 2) (half_pos hε)
    obtain ⟨K, hK⟩ := exists_nat_one_div_lt hδ
    refine ⟨K + 1, fun k hk ↦ ?_⟩
    have hpow : ((K : ℝ) + 1) ≤ (2 ^ k : ℝ) := by
      exact_mod_cast hk.trans (Nat.lt_two_pow_self (n := k)).le
    have hbound : 1 / (2 ^ k : ℝ) < δ :=
      (div_le_div_of_nonneg_left zero_le_one (by positivity) hpow).trans_lt hK
    rcases Bool.dichotomy upper with rfl | rfl
    · obtain ⟨PL, _, hlen, hge, hle⟩ := (integral_darbouxStep_approx hBdd k (half_pos hε)).2
      have hPL := hP PL ((partitionMesh_le_iff PL (by positivity) fun i ↦ (hlen i).le).trans_lt
        hbound)
      change dist (∫ x in Ioc (0 : ℝ) 1, darbouxStep F false k x) val < ε
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [abs_sub_lt_iff.mp hPL]
    · obtain ⟨PU, _, hlen, hge, hle⟩ := (integral_darbouxStep_approx hBdd k (half_pos hε)).1
      have hPU := hP PU ((partitionMesh_le_iff PU (by positivity) fun i ↦ (hlen i).le).trans_lt
        hbound)
      change dist (∫ x in Ioc (0 : ℝ) 1, darbouxStep F true k x) val < ε
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [abs_sub_lt_iff.mp hPU]
  have hu_eq : ∫ x, uLim x ∂μ = val := tendsto_nhds_unique hu_int_tendsto (hstep_val true)
  have hl_eq : ∫ x, lLim x ∂μ = val := tendsto_nhds_unique hl_int_tendsto (hstep_val false)
  have hle_ae : ∀ᵐ x ∂μ, lLim x ≤ F x ∧ F x ≤ uLim x :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun _ hx ↦
      ⟨ciSup_le fun k ↦ (darbouxStep_bounds hBdd k hx).2.1,
        le_ciInf fun k ↦ (darbouxStep_bounds hBdd k hx).2.2.1⟩
  have hdiff_zero : ∫ x, (uLim x - lLim x) ∂μ = 0 := by
    rw [integral_sub huLim_int hlLim_int, hu_eq, hl_eq, sub_self]
  have hdiff_nn : 0 ≤ᵐ[μ] (uLim - lLim) := by
    filter_upwards [hle_ae] with x ⟨h1, h2⟩; simp only [Pi.zero_apply, Pi.sub_apply]; linarith
  have hdiff_ae : (uLim - lLim) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hdiff_nn (huLim_int.sub hlLim_int)).mp hdiff_zero
  have hF_ae : uLim =ᵐ[μ] F := by
    filter_upwards [hle_ae, hdiff_ae] with x ⟨h1, h2⟩ h0
    simp only [Pi.sub_apply, Pi.zero_apply] at h0; linarith
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
    (huLim_int.congr hF_ae), ?_⟩
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_congr_ae hF_ae, hu_eq]

/-- Set-integrability version of Darboux–Lebesgue equivalence on `[0, 1]`: every Riemann-integrable
function `F` on `[0, 1]` is `IntegrableOn F (Icc 0 1) volume` with set integral equal to `val`. -/
theorem integrableOn_and_integral_eq_of_riemannIntegrableOn01 {F : ℝ → ℝ} {val : ℝ}
    (hval : HasRiemannStieltjesIntegral F id 0 1 val) :
    IntegrableOn F (Icc 0 1) volume ∧ (∫ x in Icc (0 : ℝ) 1, F x) = val := by
  obtain ⟨hint, heq⟩ := intervalIntegrable_and_integral_eq_of_riemannIntegrableOn01 hval
  refine ⟨((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint).congr_set_ae
    Ioc_ae_eq_Icc.symm, ?_⟩
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one, heq]

theorem riemannIntegrableOn01_zero : RiemannIntegrableOn01 0 :=
  ⟨0, by
    simpa [show (0 : ℝ → ℝ) = fun _ ↦ 0 from rfl] using hasRiemannStieltjesIntegral_const id 0 1 0⟩

theorem riemannIntegrableOn01_one : RiemannIntegrableOn01 (fun _ ↦ 1) :=
  ⟨1, by simpa using hasRiemannStieltjesIntegral_const id 0 1 1⟩

theorem riemannIntegrableOn01_add {F G : ℝ → ℝ}
    (hF : RiemannIntegrableOn01 F) (hG : RiemannIntegrableOn01 G) :
    RiemannIntegrableOn01 (F + G) := by
  rcases hF with ⟨v₁, hv₁⟩; rcases hG with ⟨v₂, hv₂⟩
  exact ⟨v₁ + v₂, hasRiemannStieltjesIntegral_add hv₁ hv₂⟩

theorem riemannIntegrableOn01_smul (c : ℝ) {F : ℝ → ℝ} (hF : RiemannIntegrableOn01 F) :
    RiemannIntegrableOn01 (c • F) := by
  rcases hF with ⟨v, hv⟩
  exact ⟨c * v, hasRiemannStieltjesIntegral_smul hv c⟩

/-- 1-dimensional dyadic juxtaposition of two real functions `F₀, F₁ : ℝ → ℝ` on `[0, 1]` split
at `1 / 2`: $x \mapsto F_0(2x)$ on $[0, 1/2]$ and $x \mapsto F_1(2x - 1)$ on $(1/2, 1]$. -/
noncomputable def juxtapose01 (F₀ F₁ : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x ≤ 1 / 2 then F₀ (2 * x) else F₁ (2 * x - 1)

theorem juxtapose01_def (F₀ F₁ : ℝ → ℝ) (x : ℝ) :
    juxtapose01 F₀ F₁ x = if x ≤ 1 / 2 then F₀ (2 * x) else F₁ (2 * x - 1) := rfl

private theorem clamp_mem_Icc {u v w : ℝ} (huv : u ≤ v) :
    max u (min w v) ∈ Icc u v :=
  ⟨le_max_left u _, max_le huv (min_le_right w v)⟩

/-- **Section 4.4**: If `F₀` and `F₁` are Riemann-integrable on `[0, 1]` with integrals `v₀` and
`v₁`, then their dyadic juxtaposition `juxtapose01 F₀ F₁` is Riemann-integrable on `[0, 1]` with
integral `(v₀ + v₁) / 2`. -/
theorem hasRiemannStieltjesIntegral_juxtapose {F₀ F₁ : ℝ → ℝ} {v₀ v₁ : ℝ}
    (h₀ : HasRiemannStieltjesIntegral F₀ id 0 1 v₀)
    (h₁ : HasRiemannStieltjesIntegral F₁ id 0 1 v₁) :
    HasRiemannStieltjesIntegral (juxtapose01 F₀ F₁) id 0 1 ((v₀ + v₁) / 2) := by
  obtain ⟨C₀, hC₀_nn, hBdd₀⟩ := bdd_of_riemannIntegrableOn01 ⟨v₀, h₀⟩
  obtain ⟨C₁, _, hBdd₁⟩ := bdd_of_riemannIntegrableOn01 ⟨v₁, h₁⟩
  let M : ℝ := max C₀ C₁
  have hM_nn : 0 ≤ M := le_max_of_le_left hC₀_nn
  intro ε hε
  obtain ⟨δ₀, hδ₀, hP₀⟩ := h₀ (ε / 4) (by linarith)
  obtain ⟨δ₁, hδ₁, hP₁⟩ := h₁ (ε / 4) (by linarith)
  let δ : ℝ := min (δ₀ / 2) (min (δ₁ / 2) (ε / (12 * (M + 1))))
  have hδ : 0 < δ := lt_min (half_pos hδ₀) (lt_min (half_pos hδ₁) (div_pos hε (by positivity)))
  refine ⟨δ, hδ, fun P hmesh ↦ ?_⟩
  let ptsL : Fin (P.n + 1) → ℝ := fun k ↦ 2 * min (P.pts k) (1 / 2)
  have hptsL_mono : Monotone ptsL := fun _ _ hkl ↦
    mul_le_mul_of_nonneg_left (min_le_min_right _ (P.pts_mono hkl)) (by norm_num)
  let PL : TaggedPartition 0 1 :=
    { n := P.n, pts := ptsL,
      tags := fun i ↦ max (ptsL i.castSucc) (min (2 * P.tags i) (ptsL i.succ)),
      left_eq := by simp [ptsL, P.left_eq],
      right_eq := by simp [ptsL, P.right_eq]; norm_num,
      pts_mono := hptsL_mono,
      tag_ge := fun i ↦ (clamp_mem_Icc (hptsL_mono (Nat.le_succ i.1))).1,
      tag_le := fun i ↦ (clamp_mem_Icc (hptsL_mono (Nat.le_succ i.1))).2 }
  let ptsR : Fin (P.n + 1) → ℝ := fun k ↦ 2 * max (P.pts k) (1 / 2) - 1
  have hptsR_mono : Monotone ptsR := fun _ _ hkl ↦
    sub_le_sub_right
      (mul_le_mul_of_nonneg_left (max_le_max_right _ (P.pts_mono hkl)) (by norm_num)) 1
  let PR : TaggedPartition 0 1 :=
    { n := P.n, pts := ptsR,
      tags := fun i ↦ max (ptsR i.castSucc) (min (2 * P.tags i - 1) (ptsR i.succ)),
      left_eq := by simp [ptsR, P.left_eq],
      right_eq := by simp [ptsR, P.right_eq]; norm_num,
      pts_mono := hptsR_mono,
      tag_ge := fun i ↦ (clamp_mem_Icc (hptsR_mono (Nat.le_succ i.1))).1,
      tag_le := fun i ↦ (clamp_mem_Icc (hptsR_mono (Nat.le_succ i.1))).2 }
  have hlenL_le : ∀ i : Fin P.n,
      PL.pts i.succ - PL.pts i.castSucc ≤ 2 * (P.pts i.succ - P.pts i.castSucc) := fun i ↦ by
    have hle_pts : P.pts i.castSucc ≤ P.pts i.succ := P.pts_mono (Nat.le_succ i.1)
    have hmin : min (P.pts i.succ) (1 / 2) - min (P.pts i.castSucc) (1 / 2) ≤
        P.pts i.succ - P.pts i.castSucc := by
      rcases le_total (P.pts i.succ) (1 / 2) with h1 | h1 <;>
        rcases le_total (P.pts i.castSucc) (1 / 2) with h2 | h2 <;>
        simp only [min_eq_left, min_eq_right, *] <;> linarith
    change 2 * min (P.pts i.succ) (1 / 2) - 2 * min (P.pts i.castSucc) (1 / 2) ≤
      2 * (P.pts i.succ - P.pts i.castSucc)
    linarith
  have hlenR_le : ∀ i : Fin P.n,
      PR.pts i.succ - PR.pts i.castSucc ≤ 2 * (P.pts i.succ - P.pts i.castSucc) := fun i ↦ by
    have hle_pts : P.pts i.castSucc ≤ P.pts i.succ := P.pts_mono (Nat.le_succ i.1)
    have hmax : max (P.pts i.succ) (1 / 2) - max (P.pts i.castSucc) (1 / 2) ≤
        P.pts i.succ - P.pts i.castSucc := by
      rcases le_total (P.pts i.succ) (1 / 2) with h1 | h1 <;>
        rcases le_total (P.pts i.castSucc) (1 / 2) with h2 | h2 <;>
        simp only [max_eq_left, max_eq_right, *] <;> linarith
    change (2 * max (P.pts i.succ) (1 / 2) - 1) - (2 * max (P.pts i.castSucc) (1 / 2) - 1) ≤
      2 * (P.pts i.succ - P.pts i.castSucc)
    linarith
  have hmesh_nn : 0 ≤ 2 * partitionMesh P := mul_nonneg (by norm_num) (partitionMesh_nonneg P)
  have hmeshL : partitionMesh PL < δ₀ := by
    refine (partitionMesh_le_iff PL hmesh_nn fun (i : Fin P.n) ↦
      (hlenL_le i).trans (mul_le_mul_of_nonneg_left (subinterval_le_partitionMesh P i)
        (by norm_num))).trans_lt ?_
    linarith [min_le_left (δ₀ / 2) (min (δ₁ / 2) (ε / (12 * (M + 1))))]
  have hmeshR : partitionMesh PR < δ₁ := by
    refine (partitionMesh_le_iff PR hmesh_nn fun (i : Fin P.n) ↦
      (hlenR_le i).trans (mul_le_mul_of_nonneg_left (subinterval_le_partitionMesh P i)
        (by norm_num))).trans_lt ?_
    have hδR : δ ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  let diff : Fin P.n → ℝ := fun i ↦
    juxtapose01 F₀ F₁ (P.tags i) * (P.pts i.succ - P.pts i.castSucc) -
      (F₀ (PL.tags i) * (PL.pts i.succ - PL.pts i.castSucc) +
        F₁ (PR.tags i) * (PR.pts i.succ - PR.pts i.castSucc)) / 2
  have hsum_diff_eq :
      riemannStieltjesSum P (juxtapose01 F₀ F₁) id -
        (riemannStieltjesSum PL F₀ id + riemannStieltjesSum PR F₁ id) / 2 =
      ∑ i : Fin P.n, diff i := by
    change (∑ i : Fin P.n, juxtapose01 F₀ F₁ (P.tags i) * (P.pts i.succ - P.pts i.castSucc)) -
      ((∑ i : Fin P.n, F₀ (PL.tags i) * (PL.pts i.succ - PL.pts i.castSucc)) +
        (∑ i : Fin P.n, F₁ (PR.tags i) * (PR.pts i.succ - PR.pts i.castSucc))) / 2 =
      ∑ i : Fin P.n, diff i
    rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
  have hdiff_bound : ∀ i : Fin P.n, |diff i| ≤ 3 * M * δ := fun i ↦ by
    have htagP := P.tag_mem_Icc i
    have hF0 : |F₀ (PL.tags i)| ≤ M := (hBdd₀ _ (PL.tag_mem_Icc i)).trans (le_max_left _ _)
    have hF1 : |F₁ (PR.tags i)| ≤ M := (hBdd₁ _ (PR.tag_mem_Icc i)).trans (le_max_right _ _)
    have hFjux : |juxtapose01 F₀ F₁ (P.tags i)| ≤ M := by
      dsimp only [juxtapose01]
      split_ifs with hle
      · exact (hBdd₀ _ ⟨by linarith [htagP.1], by linarith⟩).trans (le_max_left _ _)
      · exact (hBdd₁ _ ⟨by linarith [not_le.mp hle], by linarith [htagP.2]⟩).trans
          (le_max_right _ _)
    have hlen_i : P.pts i.succ - P.pts i.castSucc ≤ δ :=
      (subinterval_le_partitionMesh P i).trans hmesh.le
    have hlenL : PL.pts i.succ - PL.pts i.castSucc ≤ 2 * δ := (hlenL_le i).trans (by linarith)
    have hlenR : PR.pts i.succ - PR.pts i.castSucc ≤ 2 * δ := (hlenR_le i).trans (by linarith)
    have ht1 : |juxtapose01 F₀ F₁ (P.tags i) * (P.pts i.succ - P.pts i.castSucc)| ≤ M * δ := by
      rw [abs_mul, abs_of_nonneg (P.subinterval_nonneg i)]
      exact mul_le_mul hFjux hlen_i (P.subinterval_nonneg i) hM_nn
    have ht2 : |F₀ (PL.tags i) * (PL.pts i.succ - PL.pts i.castSucc)| ≤ 2 * M * δ := by
      rw [abs_mul, abs_of_nonneg (PL.subinterval_nonneg i)]
      exact (mul_le_mul hF0 hlenL (PL.subinterval_nonneg i) hM_nn).trans_eq (by ring)
    have ht3 : |F₁ (PR.tags i) * (PR.pts i.succ - PR.pts i.castSucc)| ≤ 2 * M * δ := by
      rw [abs_mul, abs_of_nonneg (PR.subinterval_nonneg i)]
      exact (mul_le_mul hF1 hlenR (PR.subinterval_nonneg i) hM_nn).trans_eq (by ring)
    have ht23 : |(F₀ (PL.tags i) * (PL.pts i.succ - PL.pts i.castSucc) +
        F₁ (PR.tags i) * (PR.pts i.succ - PR.pts i.castSucc)) / 2| ≤ 2 * M * δ := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact (div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add ht2 ht3))
        (by norm_num)).trans_eq (by ring)
    exact (abs_sub _ _).trans ((add_le_add ht1 ht23).trans_eq (by ring))
  have hdiff_support : ∀ i : Fin P.n, diff i ≠ 0 →
      P.pts i.castSucc ≤ 1 / 2 ∧ 1 / 2 < P.pts i.succ := by
    intro i hne
    by_contra hnot
    apply hne
    rcases le_or_gt (P.pts i.succ) (1 / 2) with hleR | hgtR
    · have hleL : P.pts i.castSucc ≤ 1 / 2 := (P.pts_mono (Nat.le_succ i.1)).trans hleR
      have htag_le : P.tags i ≤ 1 / 2 := (P.tag_le i).trans hleR
      have hPL0 : PL.pts i.castSucc = 2 * P.pts i.castSucc := congrArg (2 * ·) (min_eq_left hleL)
      have hPL1 : PL.pts i.succ = 2 * P.pts i.succ := congrArg (2 * ·) (min_eq_left hleR)
      have htagL : PL.tags i = 2 * P.tags i := by
        change max (PL.pts i.castSucc) (min (2 * P.tags i) (PL.pts i.succ)) = 2 * P.tags i
        rw [hPL0, hPL1, min_eq_left (mul_le_mul_of_nonneg_left (P.tag_le i) (by norm_num)),
          max_eq_right (mul_le_mul_of_nonneg_left (P.tag_ge i) (by norm_num))]
      have hPR0 : PR.pts i.castSucc = 0 := by dsimp [PR, ptsR]; rw [max_eq_right hleL]; norm_num
      have hPR1 : PR.pts i.succ = 0 := by dsimp [PR, ptsR]; rw [max_eq_right hleR]; norm_num
      simp only [diff, juxtapose01, htag_le, ↓reduceIte, hPL0, hPL1, htagL, hPR0, hPR1,
        sub_zero, mul_zero, add_zero]
      ring
    · have hgtL : 1 / 2 < P.pts i.castSucc := not_le.mp fun hleL ↦ hnot ⟨hleL, hgtR⟩
      have hnot_le : ¬ (P.tags i ≤ 1 / 2) := not_le.mpr (hgtL.trans_le (P.tag_ge i))
      have hPL0 : PL.pts i.castSucc = 1 := by dsimp [PL, ptsL]; rw [min_eq_right hgtL.le]; norm_num
      have hPL1 : PL.pts i.succ = 1 := by dsimp [PL, ptsL]; rw [min_eq_right hgtR.le]; norm_num
      have hPR0 : PR.pts i.castSucc = 2 * P.pts i.castSucc - 1 := by
        dsimp [PR, ptsR]; rw [max_eq_left hgtL.le]
      have hPR1 : PR.pts i.succ = 2 * P.pts i.succ - 1 := by
        dsimp [PR, ptsR]; rw [max_eq_left hgtR.le]
      have htagR : PR.tags i = 2 * P.tags i - 1 := by
        change max (PR.pts i.castSucc) (min (2 * P.tags i - 1) (PR.pts i.succ)) =
          2 * P.tags i - 1
        rw [hPR0, hPR1,
          min_eq_left (sub_le_sub_right (mul_le_mul_of_nonneg_left (P.tag_le i) (by norm_num)) 1),
          max_eq_right (sub_le_sub_right (mul_le_mul_of_nonneg_left (P.tag_ge i) (by norm_num)) 1)]
      simp only [diff, juxtapose01, hnot_le, ↓reduceIte, hPL0, hPL1, hPR0, hPR1, htagR,
        sub_self, mul_zero, zero_add]
      ring
  have hsum_le : |∑ i : Fin P.n, diff i| ≤ 3 * M * δ := by
    by_cases hex : ∃ i₀ : Fin P.n, P.pts i₀.castSucc ≤ 1 / 2 ∧ 1 / 2 < P.pts i₀.succ
    · rcases hex with ⟨i₀, hi₀L, hi₀R⟩
      rw [Finset.sum_eq_single i₀]
      · exact hdiff_bound i₀
      · intro i _ hne
        by_contra hnz
        obtain ⟨hiL, hiR⟩ := hdiff_support i hnz
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · linarith [P.pts_mono (show i.succ ≤ i₀.castSucc from hlt)]
        · linarith [P.pts_mono (show i₀.succ ≤ i.castSucc from hgt)]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ i₀))
    · have hzero : ∑ i : Fin P.n, diff i = 0 :=
        Finset.sum_eq_zero fun i _ ↦
          Classical.byContradiction fun hnz ↦ hex ⟨i, hdiff_support i hnz⟩
      rw [hzero, abs_zero]
      positivity
  have h3M : 3 * M * δ ≤ ε / 4 := by
    have hδ3 : δ ≤ ε / (12 * (M + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc
      3 * M * δ ≤ 3 * M * (ε / (12 * (M + 1))) := mul_le_mul_of_nonneg_left hδ3 (by positivity)
      _ ≤ 3 * (M + 1) * (ε / (12 * (M + 1))) := by gcongr; linarith
      _ = ε / 4 := by
          have hne : M + 1 ≠ 0 := by linarith
          field_simp [hne]
          ring
  have hPL_lt : |riemannStieltjesSum PL F₀ id - v₀| < ε / 4 := hP₀ PL hmeshL
  have hPR_lt : |riemannStieltjesSum PR F₁ id - v₁| < ε / 4 := hP₁ PR hmeshR
  calc
    |riemannStieltjesSum P (juxtapose01 F₀ F₁) id - (v₀ + v₁) / 2|
        = |(riemannStieltjesSum P (juxtapose01 F₀ F₁) id -
            (riemannStieltjesSum PL F₀ id + riemannStieltjesSum PR F₁ id) / 2) +
            ((riemannStieltjesSum PL F₀ id - v₀) + (riemannStieltjesSum PR F₁ id - v₁)) / 2| := by
          ring_nf
    _ ≤ |∑ i : Fin P.n, diff i| +
          |((riemannStieltjesSum PL F₀ id - v₀) + (riemannStieltjesSum PR F₁ id - v₁)) / 2| := by
          rw [← hsum_diff_eq]; exact abs_add_le _ _
    _ ≤ ε / 4 +
          (|riemannStieltjesSum PL F₀ id - v₀| + |riemannStieltjesSum PR F₁ id - v₁|) / 2 := by
          refine add_le_add (hsum_le.trans h3M) ?_
          rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
    _ < ε := by linarith

theorem riemannIntegrableOn01_juxtapose {F₀ F₁ : ℝ → ℝ}
    (h₀ : RiemannIntegrableOn01 F₀) (h₁ : RiemannIntegrableOn01 F₁) :
    RiemannIntegrableOn01 (juxtapose01 F₀ F₁) := by
  rcases h₀ with ⟨v₀, hv₀⟩; rcases h₁ with ⟨v₁, hv₁⟩
  exact ⟨(v₀ + v₁) / 2, hasRiemannStieltjesIntegral_juxtapose hv₀ hv₁⟩

end RiemannIntegrableSubspace

end Papers.arxiv_2406_00161
