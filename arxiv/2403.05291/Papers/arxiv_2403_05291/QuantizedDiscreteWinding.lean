module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Shiozaki, "A discrete formulation for
   three-dimensional winding number", arXiv:2403.05291 (v3), https://arxiv.org/abs/2403.05291,
   DOI: https://doi.org/10.21468/SciPostPhysCore.9.2.026. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_05291.DiscreteEigenframes
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Quantized Discrete Three-Dimensional Winding Number

Formalization of Section II.B (`arXiv:2403.05291v3`, Eqs. (24)–(27)):
1. Increasing rearrangement `sortFourAngles` of the four cube gap angles $(\theta_0, \theta_1,
   \theta_2, \theta_3)$ around an edge and elementary sorted sub-interval link variables
   `sortedSubintervalLink` $e^{i A^\uparrow_{v_a v_b}(j, j+1)}$ (Eq. (24)).
2. Modified $U(1)$ edge link variables `modifiedFourCubeLink` and `modifiedPlaquetteSideLink`
   $e^{i \tilde A_{v_a v_b \to p_{k, k+1}}}$ formed by taking the oriented product of elementary
   sorted links between $\theta_k$ and $\theta_{k+1}$ (Eq. (25)).
3. Cyclic crossing-count cancellation `sum_sign_subintervalCovered_eq_zero` and the exact unit
   product identity `prod_modifiedFourCubeLink_eq_one` around every lattice edge.
4. Modified plaquette holonomy `modifiedPlaquetteHolonomy`, modified plaquette flux
   `modifiedPlaquetteFlux` $\tilde \Phi_p$ (Eq. (26)), discrete winding number
   `discreteWindingNumber` $W_3^{\mathrm{dis}}$ (Eq. (27)), manifest integer quantization
   `exp_two_pi_I_mul_discreteWindingNumber_eq_one` and `exists_int_discreteWindingNumber`, and
   exact agreement `discreteWindingNumber_eq_unmodified_of_two_gaps` when adjacent cube gaps take
   at most two distinct values.

All results are proven under standard Lean axioms inside `namespace Papers.arxiv_2403_05291`.
-/

public section

namespace Papers.arxiv_2403_05291

open Complex Matrix
open scoped Real

/-! ### 1. Increasing Rearrangement of Four Edge-Adjacent Cube Gap Angles (Eq. (24)) -/

/-- Increasing rearrangement $\theta_0^\uparrow \le \theta_1^\uparrow \le \theta_2^\uparrow \le
\theta_3^\uparrow$ of four cube gap angles $(\theta_0, \theta_1, \theta_2, \theta_3)$ around an
edge (Eq. (24)). -/
noncomputable def sortFourAngles (θ₀ θ₁ θ₂ θ₃ : ℝ) : Fin 4 → ℝ :=
  ![θ₀, θ₁, θ₂, θ₃] ∘ Tuple.sort ![θ₀, θ₁, θ₂, θ₃]

theorem sortFourAngles_def (θ₀ θ₁ θ₂ θ₃ : ℝ) :
    sortFourAngles θ₀ θ₁ θ₂ θ₃ = ![θ₀, θ₁, θ₂, θ₃] ∘ Tuple.sort ![θ₀, θ₁, θ₂, θ₃] := by rfl

theorem sortFourAngles_apply (θ₀ θ₁ θ₂ θ₃ : ℝ) (i : Fin 4) :
    sortFourAngles θ₀ θ₁ θ₂ θ₃ i = ![θ₀, θ₁, θ₂, θ₃] (Tuple.sort ![θ₀, θ₁, θ₂, θ₃] i) := by rfl

/-- The sorted quadruple $\theta_0^\uparrow \le \theta_1^\uparrow \le \theta_2^\uparrow \le
\theta_3^\uparrow$ is monotone nondecreasing. -/
theorem sortFourAngles_mono (θ₀ θ₁ θ₂ θ₃ : ℝ) : Monotone (sortFourAngles θ₀ θ₁ θ₂ θ₃) :=
  Tuple.monotone_sort ![θ₀, θ₁, θ₂, θ₃]

/-- There exists a permutation $\sigma \in S_4$ realizing `sortFourAngles θ₀ θ₁ θ₂ θ₃` as a
rearrangement of $(\theta_0, \theta_1, \theta_2, \theta_3)$. -/
theorem sortFourAngles_perm (θ₀ θ₁ θ₂ θ₃ : ℝ) :
    ∃ σ : Equiv.Perm (Fin 4),
      ∀ i : Fin 4, sortFourAngles θ₀ θ₁ θ₂ θ₃ i = ![θ₀, θ₁, θ₂, θ₃] (σ i) :=
  ⟨Tuple.sort ![θ₀, θ₁, θ₂, θ₃], fun _ ↦ rfl⟩

/-- Every entry $\theta_i^\uparrow$ of the sorted quadruple equals one of
$\theta_0, \theta_1, \theta_2, \theta_3$. -/
theorem sortFourAngles_mem_range (θ₀ θ₁ θ₂ θ₃ : ℝ) (i : Fin 4) :
    ∃ k : Fin 4, sortFourAngles θ₀ θ₁ θ₂ θ₃ i = ![θ₀, θ₁, θ₂, θ₃] k :=
  ⟨Tuple.sort ![θ₀, θ₁, θ₂, θ₃] i, rfl⟩

/-- Membership equivalence between the values of `sortFourAngles θ₀ θ₁ θ₂ θ₃` and
$(\theta_0, \theta_1, \theta_2, \theta_3)$. -/
theorem exists_sortFourAngles_eq_iff (θ₀ θ₁ θ₂ θ₃ x : ℝ) :
    (∃ i : Fin 4, sortFourAngles θ₀ θ₁ θ₂ θ₃ i = x) ↔
      (∃ k : Fin 4, ![θ₀, θ₁, θ₂, θ₃] k = x) := by
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨Tuple.sort ![θ₀, θ₁, θ₂, θ₃] i, hi⟩, fun ⟨k, hk⟩ ↦ ?_⟩
  exact ⟨(Tuple.sort ![θ₀, θ₁, θ₂, θ₃]).symm k, by simpa [sortFourAngles_apply] using hk⟩

/-! ### 2. Elementary Sorted Sub-Interval Link Variables $e^{i A^\uparrow_{v_a v_b}(j, j+1)}$ -/

/-- Compatibility of eigenvalue counts in the $j$-th sorted sub-interval $[\theta_j^\uparrow,
\theta_{j+1}^\uparrow]$ between vertex eigenframes `Eva` and `Evb`. -/
abbrev SortedSubCountEq {N : ℕ} (Eva Evb : VertexEigenframe N) (θ₀ θ₁ θ₂ θ₃ : ℝ) (j : Fin 3) :
    Prop :=
  subCount Eva (sortFourAngles θ₀ θ₁ θ₂ θ₃ j.castSucc) (sortFourAngles θ₀ θ₁ θ₂ θ₃ j.succ) =
    subCount Evb (sortFourAngles θ₀ θ₁ θ₂ θ₃ j.castSucc) (sortFourAngles θ₀ θ₁ θ₂ θ₃ j.succ)

/-- Elementary sorted sub-interval link variable $e^{i A^\uparrow_{v_a v_b}(j, j+1)} =
\det[\gamma_{\theta_j^\uparrow, \theta_{j+1}^\uparrow}(v_b)^\dagger
\gamma_{\theta_j^\uparrow, \theta_{j+1}^\uparrow}(v_a)]$ for $j \in \{0, 1, 2\}$ (Eq. (24)). -/
noncomputable def sortedSubintervalLink {N : ℕ} (Eva Evb : VertexEigenframe N)
    (θ₀ θ₁ θ₂ θ₃ : ℝ) (j : Fin 3) (hcount : SortedSubCountEq Eva Evb θ₀ θ₁ θ₂ θ₃ j) : ℂ :=
  (overlapMatrix Eva Evb (sortFourAngles θ₀ θ₁ θ₂ θ₃ j.castSucc)
    (sortFourAngles θ₀ θ₁ θ₂ θ₃ j.succ) rfl hcount.symm).det

theorem sortedSubintervalLink_def {N : ℕ} (Eva Evb : VertexEigenframe N)
    (θ₀ θ₁ θ₂ θ₃ : ℝ) (j : Fin 3) (hcount : SortedSubCountEq Eva Evb θ₀ θ₁ θ₂ θ₃ j) :
    sortedSubintervalLink Eva Evb θ₀ θ₁ θ₂ θ₃ j hcount =
      (overlapMatrix Eva Evb (sortFourAngles θ₀ θ₁ θ₂ θ₃ j.castSucc)
        (sortFourAngles θ₀ θ₁ θ₂ θ₃ j.succ) rfl hcount.symm).det := by rfl

/-- When $\theta_j^\uparrow = \theta_{j+1}^\uparrow$, the elementary sorted sub-interval link
equals $1$ (the $0 \times 0$ determinant). -/
theorem sortedSubintervalLink_eq_one_of_eq {N : ℕ} (Eva Evb : VertexEigenframe N)
    (θ₀ θ₁ θ₂ θ₃ : ℝ) (j : Fin 3) (hcount : SortedSubCountEq Eva Evb θ₀ θ₁ θ₂ θ₃ j)
    (hθ : sortFourAngles θ₀ θ₁ θ₂ θ₃ j.castSucc = sortFourAngles θ₀ θ₁ θ₂ θ₃ j.succ) :
    sortedSubintervalLink Eva Evb θ₀ θ₁ θ₂ θ₃ j hcount = 1 := by
  have h0 : ∀ {θ₁ θ₂ : ℝ} (_h : θ₁ = θ₂) (m : ℕ) (_hm : m = 0) (ha : subCount Eva θ₁ θ₂ = m)
      (hb : subCount Evb θ₁ θ₂ = m), (overlapMatrix Eva Evb θ₁ θ₂ ha hb).det = 1 := by
    rintro θ₁ _ rfl m rfl _ _; exact Matrix.det_fin_zero
  exact h0 hθ _ (hθ ▸ subCount_self Eva _) rfl hcount.symm

/-- When $\theta_j^\uparrow = \theta_{j+1}^\uparrow$, the elementary sorted sub-interval link
is nonzero. -/
theorem sortedSubintervalLink_ne_zero_of_eq {N : ℕ} (Eva Evb : VertexEigenframe N)
    (θ₀ θ₁ θ₂ θ₃ : ℝ) (j : Fin 3) (hcount : SortedSubCountEq Eva Evb θ₀ θ₁ θ₂ θ₃ j)
    (hθ : sortFourAngles θ₀ θ₁ θ₂ θ₃ j.castSucc = sortFourAngles θ₀ θ₁ θ₂ θ₃ j.succ) :
    sortedSubintervalLink Eva Evb θ₀ θ₁ θ₂ θ₃ j hcount ≠ 0 := by
  rw [sortedSubintervalLink_eq_one_of_eq Eva Evb θ₀ θ₁ θ₂ θ₃ j hcount hθ]; exact one_ne_zero

/-- Reversing the edge orientation $v_a \leftrightarrow v_b$ conjugates the elementary sorted
sub-interval link variable. -/
theorem sortedSubintervalLink_swap_vertices {N : ℕ} (Eva Evb : VertexEigenframe N)
    (θ₀ θ₁ θ₂ θ₃ : ℝ) (j : Fin 3) (hcount : SortedSubCountEq Eva Evb θ₀ θ₁ θ₂ θ₃ j) :
    sortedSubintervalLink Evb Eva θ₀ θ₁ θ₂ θ₃ j hcount.symm =
      star (sortedSubintervalLink Eva Evb θ₀ θ₁ θ₂ θ₃ j hcount) := by
  rw [sortedSubintervalLink_def, sortedSubintervalLink_def]
  have hswap : ∀ {m₁ m₂ : ℕ} (_hm : m₁ = m₂) {φ₁ φ₂ : ℝ}
      (ha : subCount Eva φ₁ φ₂ = m₁) (hb : subCount Evb φ₁ φ₂ = m₁)
      (hb' : subCount Evb φ₁ φ₂ = m₂) (ha' : subCount Eva φ₁ φ₂ = m₂),
      (overlapMatrix Evb Eva φ₁ φ₂ hb' ha').det = star (overlapMatrix Eva Evb φ₁ φ₂ ha hb).det := by
    rintro m₁ _ rfl φ₁ φ₂ ha hb _ _
    have hstar : overlapMatrix Evb Eva φ₁ φ₂ hb ha = (overlapMatrix Eva Evb φ₁ φ₂ ha hb)ᴴ := by
      ext r c; simp [overlapMatrix_apply, Matrix.conjTranspose_apply, mul_comm]
    rw [hstar, Matrix.det_conjTranspose]
  exact hswap hcount rfl hcount.symm rfl hcount

/-! ### 3. Modified $U(1)$ Edge Link Variables and Cyclic Crossing Cancellation (Eq. (25)) -/

/-- Covering predicate indicating whether the sorted sub-interval $[\theta_j^\uparrow,
\theta_{j+1}^\uparrow]$ lies inside the interval spanned by $\theta_k$ and $\theta_{k+1}$
(Eq. (25)). -/
def subintervalCovered (θ₀ θ₁ θ₂ θ₃ : ℝ) (k : Fin 4) (j : Fin 3) : Prop :=
  min (![θ₀, θ₁, θ₂, θ₃] k) (![θ₀, θ₁, θ₂, θ₃] (k + 1)) ≤
    sortFourAngles θ₀ θ₁ θ₂ θ₃ j.castSucc ∧
  sortFourAngles θ₀ θ₁ θ₂ θ₃ j.succ ≤
    max (![θ₀, θ₁, θ₂, θ₃] k) (![θ₀, θ₁, θ₂, θ₃] (k + 1))

theorem subintervalCovered_def (θ₀ θ₁ θ₂ θ₃ : ℝ) (k : Fin 4) (j : Fin 3) :
    subintervalCovered θ₀ θ₁ θ₂ θ₃ k j =
      (min (![θ₀, θ₁, θ₂, θ₃] k) (![θ₀, θ₁, θ₂, θ₃] (k + 1)) ≤
        sortFourAngles θ₀ θ₁ θ₂ θ₃ j.castSucc ∧
      sortFourAngles θ₀ θ₁ θ₂ θ₃ j.succ ≤
        max (![θ₀, θ₁, θ₂, θ₃] k) (![θ₀, θ₁, θ₂, θ₃] (k + 1))) := by rfl

@[simp] theorem subintervalCovered_iff (θ₀ θ₁ θ₂ θ₃ : ℝ) (k : Fin 4) (j : Fin 3) :
    subintervalCovered θ₀ θ₁ θ₂ θ₃ k j ↔
      min (![θ₀, θ₁, θ₂, θ₃] k) (![θ₀, θ₁, θ₂, θ₃] (k + 1)) ≤
        sortFourAngles θ₀ θ₁ θ₂ θ₃ j.castSucc ∧
      sortFourAngles θ₀ θ₁ θ₂ θ₃ j.succ ≤
        max (![θ₀, θ₁, θ₂, θ₃] k) (![θ₀, θ₁, θ₂, θ₃] (k + 1)) := by rfl

noncomputable instance instDecidablePredSubintervalCovered (θ₀ θ₁ θ₂ θ₃ : ℝ) (k : Fin 4) :
    DecidablePred (subintervalCovered θ₀ θ₁ θ₂ θ₃ k) :=
  fun _ ↦ Classical.propDecidable _

/-- Modified discrete $U(1)$ edge link variable $e^{i \tilde A_{v_a v_b \to p_{k, k+1}}}$ for the
$k$-th incident plaquette ($k \in \{0, 1, 2, 3\}$) around an edge $v_a \to v_b$ with adjacent cube
gap angles $(\theta_0, \theta_1, \theta_2, \theta_3)$ (Eq. (25)). -/
noncomputable def modifiedFourCubeLink {N : ℕ} (Eva Evb : VertexEigenframe N) (θ₀ θ₁ θ₂ θ₃ : ℝ)
    (hcount : ∀ j : Fin 3, SortedSubCountEq Eva Evb θ₀ θ₁ θ₂ θ₃ j) (k : Fin 4) : ℂ :=
  complexUnitPow
    (∏ j : Fin 3,
      if subintervalCovered θ₀ θ₁ θ₂ θ₃ k j then
        sortedSubintervalLink Eva Evb θ₀ θ₁ θ₂ θ₃ j (hcount j)
      else 1)
    (Real.sign (![θ₀, θ₁, θ₂, θ₃] k - ![θ₀, θ₁, θ₂, θ₃] (k + 1)))

theorem modifiedFourCubeLink_def {N : ℕ} (Eva Evb : VertexEigenframe N) (θ₀ θ₁ θ₂ θ₃ : ℝ)
    (hcount : ∀ j : Fin 3, SortedSubCountEq Eva Evb θ₀ θ₁ θ₂ θ₃ j) (k : Fin 4) :
    modifiedFourCubeLink Eva Evb θ₀ θ₁ θ₂ θ₃ hcount k =
      complexUnitPow
        (∏ j : Fin 3,
          if subintervalCovered θ₀ θ₁ θ₂ θ₃ k j then
            sortedSubintervalLink Eva Evb θ₀ θ₁ θ₂ θ₃ j (hcount j)
          else 1)
        (Real.sign (![θ₀, θ₁, θ₂, θ₃] k - ![θ₀, θ₁, θ₂, θ₃] (k + 1))) := by rfl

/-- Cyclic crossing-count cancellation: for any strict sorted sub-interval
$\theta_j^\uparrow < \theta_{j+1}^\uparrow$, the signed count of cyclic transitions
$\theta_k \to \theta_{k+1}$ ($k \in \{0, 1, 2, 3\}$) covering $[\theta_j^\uparrow,
\theta_{j+1}^\uparrow]$ vanishes identically. -/
theorem sum_sign_subintervalCovered_eq_zero (θ₀ θ₁ θ₂ θ₃ : ℝ) (j : Fin 3)
    (hlt : sortFourAngles θ₀ θ₁ θ₂ θ₃ j.castSucc < sortFourAngles θ₀ θ₁ θ₂ θ₃ j.succ) :
    (∑ k : Fin 4,
      if subintervalCovered θ₀ θ₁ θ₂ θ₃ k j then
        Real.sign (![θ₀, θ₁, θ₂, θ₃] k - ![θ₀, θ₁, θ₂, θ₃] (k + 1))
      else 0) = 0 := by
  set s := sortFourAngles θ₀ θ₁ θ₂ θ₃
  set θlo := s j.castSucc; set θhi := s j.succ; set y := (θlo + θhi) / 2
  have hy_lo : θlo < y := by dsimp [y]; linarith
  have hy_hi : y < θhi := by dsimp [y]; linarith
  obtain ⟨σ, hσ⟩ := sortFourAngles_perm θ₀ θ₁ θ₂ θ₃
  have hsplit : ∀ k : Fin 4, ![θ₀, θ₁, θ₂, θ₃] k ≤ θlo ∨ θhi ≤ ![θ₀, θ₁, θ₂, θ₃] k := fun k ↦ by
    have hk : ![θ₀, θ₁, θ₂, θ₃] k = s (σ.symm k) := by simpa [s] using (hσ (σ.symm k)).symm
    rw [hk]; by_cases hle : σ.symm k ≤ j.castSucc
    · exact Or.inl (sortFourAngles_mono θ₀ θ₁ θ₂ θ₃ hle)
    · refine Or.inr (sortFourAngles_mono θ₀ θ₁ θ₂ θ₃ ?_)
      rw [Fin.le_def, Fin.val_succ]; rw [Fin.le_def, Fin.val_castSucc] at hle; omega
  have hterm : ∀ k : Fin 4,
      (if subintervalCovered θ₀ θ₁ θ₂ θ₃ k j then
          Real.sign (![θ₀, θ₁, θ₂, θ₃] k - ![θ₀, θ₁, θ₂, θ₃] (k + 1)) else 0) =
        (if ![θ₀, θ₁, θ₂, θ₃] (k + 1) < y then (1 : ℝ) else 0) -
          (if ![θ₀, θ₁, θ₂, θ₃] k < y then (1 : ℝ) else 0) := fun k ↦ by
    rcases hsplit k with ha | ha <;> rcases hsplit (k + 1) with hb | hb
    · have hcov : ¬ subintervalCovered θ₀ θ₁ θ₂ θ₃ k j := by
        rw [subintervalCovered_iff]; rintro ⟨_, hmax⟩; linarith [max_le ha hb]
      simp only [hcov, ↓reduceIte, lt_of_le_of_lt ha hy_lo, lt_of_le_of_lt hb hy_lo, sub_self]
    · have hcov : subintervalCovered θ₀ θ₁ θ₂ θ₃ k j :=
        ⟨min_le_of_left_le ha, le_max_of_le_right hb⟩
      have hneg : ![θ₀, θ₁, θ₂, θ₃] k - ![θ₀, θ₁, θ₂, θ₃] (k + 1) < 0 := by linarith
      simp only [hcov, ↓reduceIte, Real.sign_of_neg hneg, lt_of_le_of_lt ha hy_lo,
        not_lt.mpr (le_trans hy_hi.le hb), zero_sub]
    · have hcov : subintervalCovered θ₀ θ₁ θ₂ θ₃ k j :=
        ⟨min_le_of_right_le hb, le_max_of_le_left ha⟩
      have hpos : 0 < ![θ₀, θ₁, θ₂, θ₃] k - ![θ₀, θ₁, θ₂, θ₃] (k + 1) := by linarith
      simp only [hcov, ↓reduceIte, Real.sign_of_pos hpos, not_lt.mpr (le_trans hy_hi.le ha),
        lt_of_le_of_lt hb hy_lo, sub_zero]
    · have hcov : ¬ subintervalCovered θ₀ θ₁ θ₂ θ₃ k j := by
        rw [subintervalCovered_iff]; rintro ⟨hmin, _⟩; linarith [le_min ha hb]
      simp only [hcov, ↓reduceIte, not_lt.mpr (le_trans hy_hi.le ha),
        not_lt.mpr (le_trans hy_hi.le hb), sub_self]
  simp_rw [hterm]; simp only [Fin.sum_univ_four, Fin.reduceAdd]; ring

/-- Exact unit product identity around every lattice edge:
$\prod_{k=0}^3 e^{i \tilde A_{v_a v_b \to p_{k, k+1}}} = 1$. -/
theorem prod_modifiedFourCubeLink_eq_one {N : ℕ} (Eva Evb : VertexEigenframe N)
    (θ₀ θ₁ θ₂ θ₃ : ℝ) (hcount : ∀ j : Fin 3, SortedSubCountEq Eva Evb θ₀ θ₁ θ₂ θ₃ j)
    (hne : ∀ j : Fin 3, sortedSubintervalLink Eva Evb θ₀ θ₁ θ₂ θ₃ j (hcount j) ≠ 0) :
    (∏ k : Fin 4, modifiedFourCubeLink Eva Evb θ₀ θ₁ θ₂ θ₃ hcount k) = 1 := by
  have hprod3 : ∀ (f : Fin 3 → ℂ) (s : ℝ),
      complexUnitPow (∏ j : Fin 3, f j) s = ∏ j : Fin 3, complexUnitPow (f j) s := fun f s ↦ by
    simp only [Fin.prod_univ_three, complexUnitPow_mul]
  simp_rw [modifiedFourCubeLink_def, hprod3]; rw [Finset.prod_comm]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  rcases lt_or_eq_of_le (sortFourAngles_mono θ₀ θ₁ θ₂ θ₃ (Fin.castSucc_le_succ j)) with hlt | heq
  · set z : ℂ := sortedSubintervalLink Eva Evb θ₀ θ₁ θ₂ θ₃ j (hcount j)
    let expInt (k : Fin 4) : ℤ :=
      if subintervalCovered θ₀ θ₁ θ₂ θ₃ k j then
        if 0 < ![θ₀, θ₁, θ₂, θ₃] k - ![θ₀, θ₁, θ₂, θ₃] (k + 1) then 1
        else if ![θ₀, θ₁, θ₂, θ₃] k - ![θ₀, θ₁, θ₂, θ₃] (k + 1) < 0 then -1 else 0
      else 0
    have hfactor : ∀ k : Fin 4,
        complexUnitPow (if subintervalCovered θ₀ θ₁ θ₂ θ₃ k j then z else 1)
          (Real.sign (![θ₀, θ₁, θ₂, θ₃] k - ![θ₀, θ₁, θ₂, θ₃] (k + 1))) = z ^ expInt k ∧
        (expInt k : ℝ) = if subintervalCovered θ₀ θ₁ θ₂ θ₃ k j then
          Real.sign (![θ₀, θ₁, θ₂, θ₃] k - ![θ₀, θ₁, θ₂, θ₃] (k + 1)) else 0 := fun k ↦ by
      by_cases hcov : subintervalCovered θ₀ θ₁ θ₂ θ₃ k j
      · rcases lt_trichotomy (![θ₀, θ₁, θ₂, θ₃] k - ![θ₀, θ₁, θ₂, θ₃] (k + 1)) 0 with hs | hs | hs
        · simp only [expInt, hcov, ↓reduceIte, hs, not_lt.mpr hs.le, Real.sign_of_neg hs,
            complexUnitPow_of_neg (by norm_num : (-1 : ℝ) < 0), _root_.zpow_neg_one, Int.cast_neg,
            Int.cast_one, and_self]
        · simp only [expInt, hcov, ↓reduceIte, hs, lt_irrefl, Real.sign_zero,
            complexUnitPow_zero, zpow_zero, Int.cast_zero, and_self]
        · simp only [expInt, hcov, ↓reduceIte, hs, Real.sign_of_pos hs,
            complexUnitPow_of_pos zero_lt_one, zpow_one, Int.cast_one, and_self]
      · refine ⟨?_, by simp only [expInt, hcov, ↓reduceIte, Int.cast_zero]⟩
        simp only [expInt, hcov, ↓reduceIte, zpow_zero]
        rcases lt_trichotomy (Real.sign (![θ₀, θ₁, θ₂, θ₃] k - ![θ₀, θ₁, θ₂, θ₃] (k + 1))) 0 with
          hs | hs | hs <;> simp [hs]
    simp_rw [(hfactor _).1]
    have hsumR : ((∑ k : Fin 4, expInt k : ℤ) : ℝ) = 0 := by
      push_cast; simp_rw [(hfactor _).2]
      exact sum_sign_subintervalCovered_eq_zero θ₀ θ₁ θ₂ θ₃ j hlt
    have hsumZ : expInt 0 + expInt 1 + expInt 2 + expInt 3 = 0 := by
      simpa only [Fin.sum_univ_four, add_assoc] using Int.cast_eq_zero.mp hsumR
    simp only [Fin.prod_univ_four]
    rw [← zpow_add₀ (hne j), ← zpow_add₀ (hne j), ← zpow_add₀ (hne j), hsumZ, zpow_zero]
  · refine Finset.prod_eq_one fun k _ ↦ ?_
    rw [sortedSubintervalLink_eq_one_of_eq Eva Evb θ₀ θ₁ θ₂ θ₃ j (hcount j) heq, ite_self]
    rcases lt_trichotomy (Real.sign (![θ₀, θ₁, θ₂, θ₃] k - ![θ₀, θ₁, θ₂, θ₃] (k + 1))) 0 with
      hs | hs | hs <;> simp [hs]

/-! ### 4. Modified Plaquette Holonomy, Modified Flux, and Integer Quantization (Eqs. (26)–(27)) -/

section LatticeModified

variable {Lx Ly Lz N : ℕ} [NeZero Lx] [NeZero Ly] [NeZero Lz]

/-- Compatibility of sorted sub-interval eigenvalue counts across every lattice edge. -/
abbrev EdgeSortedCountCompatible
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ) : Prop :=
  ∀ (e : LatticeEdge Lx Ly Lz) (j : Fin 3),
    SortedSubCountEq (E e.2) (E (stepPos e.1 e.2))
      (θ (edgeCube e 0)) (θ (edgeCube e 1)) (θ (edgeCube e 2)) (θ (edgeCube e 3)) j

/-- Modified discrete $U(1)$ link variable $e^{i \tilde A_{v_a v_{a+1} \to p}}$ along boundary
side `a : Fin 4` (`v_a → v_{a+1}`) of plaquette `p` (Eq. (25)). -/
noncomputable def modifiedPlaquetteSideLink
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (hcount : EdgeSortedCountCompatible E θ) (p : LatticePlaquette Lx Ly Lz) (a : Fin 4) : ℂ :=
  let ek := plaquetteSideEquivEdgeIncidence (p, a)
  if 0 ≤ (plaquetteSide p a).2 then
    modifiedFourCubeLink (E ek.1.2) (E (stepPos ek.1.1 ek.1.2))
      (θ (edgeCube ek.1 0)) (θ (edgeCube ek.1 1))
      (θ (edgeCube ek.1 2)) (θ (edgeCube ek.1 3)) (hcount ek.1) ek.2
  else
    complexUnitPow
      (modifiedFourCubeLink (E (stepPos ek.1.1 ek.1.2)) (E ek.1.2)
        (θ (edgeCube ek.1 0)) (θ (edgeCube ek.1 1))
        (θ (edgeCube ek.1 2)) (θ (edgeCube ek.1 3)) (fun j ↦ (hcount ek.1 j).symm) ek.2) (-1)

theorem modifiedPlaquetteSideLink_def
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (hcount : EdgeSortedCountCompatible E θ) (p : LatticePlaquette Lx Ly Lz) (a : Fin 4) :
    modifiedPlaquetteSideLink E θ hcount p a =
      let ek := plaquetteSideEquivEdgeIncidence (p, a)
      if 0 ≤ (plaquetteSide p a).2 then
        modifiedFourCubeLink (E ek.1.2) (E (stepPos ek.1.1 ek.1.2))
          (θ (edgeCube ek.1 0)) (θ (edgeCube ek.1 1))
          (θ (edgeCube ek.1 2)) (θ (edgeCube ek.1 3)) (hcount ek.1) ek.2
      else
        complexUnitPow
          (modifiedFourCubeLink (E (stepPos ek.1.1 ek.1.2)) (E ek.1.2)
            (θ (edgeCube ek.1 0)) (θ (edgeCube ek.1 1))
            (θ (edgeCube ek.1 2)) (θ (edgeCube ek.1 3)) (fun j ↦ (hcount ek.1 j).symm) ek.2)
          (-1) := by rfl

theorem modifiedPlaquetteSideLink_edgePlaquette_zero
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (hcount : EdgeSortedCountCompatible E θ) (e : LatticeEdge Lx Ly Lz) :
    modifiedPlaquetteSideLink E θ hcount (edgePlaquette e 0) 3 =
      complexUnitPow (modifiedFourCubeLink (E (stepPos e.1 e.2)) (E e.2)
        (θ (edgeCube e 0)) (θ (edgeCube e 1)) (θ (edgeCube e 2)) (θ (edgeCube e 3))
        (fun j ↦ (hcount e j).symm) 0) (-1) := by
  rw [modifiedPlaquetteSideLink_def, ← plaquetteSideEquivEdgeIncidence_symm_apply_zero,
    Equiv.apply_symm_apply, plaquetteSide_edgePlaquette_zero]; norm_num

theorem modifiedPlaquetteSideLink_edgePlaquette_one
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (hcount : EdgeSortedCountCompatible E θ) (e : LatticeEdge Lx Ly Lz) :
    modifiedPlaquetteSideLink E θ hcount (edgePlaquette e 1) 0 =
      modifiedFourCubeLink (E e.2) (E (stepPos e.1 e.2))
        (θ (edgeCube e 0)) (θ (edgeCube e 1)) (θ (edgeCube e 2)) (θ (edgeCube e 3))
        (hcount e) 1 := by
  rw [modifiedPlaquetteSideLink_def, ← plaquetteSideEquivEdgeIncidence_symm_apply_one,
    Equiv.apply_symm_apply, plaquetteSide_edgePlaquette_one]; norm_num

theorem modifiedPlaquetteSideLink_edgePlaquette_two
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (hcount : EdgeSortedCountCompatible E θ) (e : LatticeEdge Lx Ly Lz) :
    modifiedPlaquetteSideLink E θ hcount (edgePlaquette e 2) 1 =
      modifiedFourCubeLink (E e.2) (E (stepPos e.1 e.2))
        (θ (edgeCube e 0)) (θ (edgeCube e 1)) (θ (edgeCube e 2)) (θ (edgeCube e 3))
        (hcount e) 2 := by
  rw [modifiedPlaquetteSideLink_def, ← plaquetteSideEquivEdgeIncidence_symm_apply_two,
    Equiv.apply_symm_apply, plaquetteSide_edgePlaquette_two]; norm_num

theorem modifiedPlaquetteSideLink_edgePlaquette_three
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (hcount : EdgeSortedCountCompatible E θ) (e : LatticeEdge Lx Ly Lz) :
    modifiedPlaquetteSideLink E θ hcount (edgePlaquette e 3) 2 =
      complexUnitPow (modifiedFourCubeLink (E (stepPos e.1 e.2)) (E e.2)
        (θ (edgeCube e 0)) (θ (edgeCube e 1)) (θ (edgeCube e 2)) (θ (edgeCube e 3))
        (fun j ↦ (hcount e j).symm) 3) (-1) := by
  rw [modifiedPlaquetteSideLink_def, ← plaquetteSideEquivEdgeIncidence_symm_apply_three,
    Equiv.apply_symm_apply, plaquetteSide_edgePlaquette_three]; norm_num

/-- Modified discrete holonomy $e^{i \tilde A_{v_3 v_0 \to p}} e^{i \tilde A_{v_2 v_3 \to p}}
e^{i \tilde A_{v_1 v_2 \to p}} e^{i \tilde A_{v_0 v_1 \to p}}$ around the boundary of plaquette
`p` (Eq. (26)). -/
noncomputable def modifiedPlaquetteHolonomy
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (hcount : EdgeSortedCountCompatible E θ) (p : LatticePlaquette Lx Ly Lz) : ℂ :=
  modifiedPlaquetteSideLink E θ hcount p 3 * modifiedPlaquetteSideLink E θ hcount p 2 *
    modifiedPlaquetteSideLink E θ hcount p 1 * modifiedPlaquetteSideLink E θ hcount p 0

theorem modifiedPlaquetteHolonomy_def
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (hcount : EdgeSortedCountCompatible E θ) (p : LatticePlaquette Lx Ly Lz) :
    modifiedPlaquetteHolonomy E θ hcount p =
      modifiedPlaquetteSideLink E θ hcount p 3 * modifiedPlaquetteSideLink E θ hcount p 2 *
        modifiedPlaquetteSideLink E θ hcount p 1 * modifiedPlaquetteSideLink E θ hcount p 0 := by
  rfl

/-- Modified discrete plaquette flux $\tilde \Phi_p = \mathrm{Arg}[e^{i \tilde A_{v_3 v_0 \to p}}
e^{i \tilde A_{v_2 v_3 \to p}} e^{i \tilde A_{v_1 v_2 \to p}} e^{i \tilde A_{v_0 v_1 \to p}}]$
(Eq. (26)). -/
noncomputable def modifiedPlaquetteFlux
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (hcount : EdgeSortedCountCompatible E θ) (p : LatticePlaquette Lx Ly Lz) : ℝ :=
  Complex.arg (modifiedPlaquetteHolonomy E θ hcount p)

theorem modifiedPlaquetteFlux_def
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (hcount : EdgeSortedCountCompatible E θ) (p : LatticePlaquette Lx Ly Lz) :
    modifiedPlaquetteFlux E θ hcount p =
      Complex.arg (modifiedPlaquetteHolonomy E θ hcount p) := by rfl

/-- Discretized three-dimensional winding number
$W_3^{\mathrm{dis}}[g] = \frac{1}{2\pi} \sum_p \tilde \Phi_p$ (Eq. (27)). -/
noncomputable def discreteWindingNumber
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (hcount : EdgeSortedCountCompatible E θ) : ℝ :=
  (1 / (2 * Real.pi)) * ∑ p : LatticePlaquette Lx Ly Lz, modifiedPlaquetteFlux E θ hcount p

theorem discreteWindingNumber_def
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (hcount : EdgeSortedCountCompatible E θ) :
    discreteWindingNumber E θ hcount =
      (1 / (2 * Real.pi)) *
        ∑ p : LatticePlaquette Lx Ly Lz, modifiedPlaquetteFlux E θ hcount p := by rfl

private lemma modifiedFourCubeLink_reverse_proportional (Eva Evb : VertexEigenframe N)
    (θ₀ θ₁ θ₂ θ₃ : ℝ) (hcount : ∀ j : Fin 3, SortedSubCountEq Eva Evb θ₀ θ₁ θ₂ θ₃ j)
    (hne : ∀ j : Fin 3, sortedSubintervalLink Eva Evb θ₀ θ₁ θ₂ θ₃ j (hcount j) ≠ 0) (k : Fin 4) :
    ∃ r : ℝ, 0 < r ∧
      complexUnitPow
        (modifiedFourCubeLink Evb Eva θ₀ θ₁ θ₂ θ₃ (fun j ↦ (hcount j).symm) k) (-1) =
        (r : ℂ) * modifiedFourCubeLink Eva Evb θ₀ θ₁ θ₂ θ₃ hcount k := by
  let z : ℂ := ∏ j : Fin 3,
    if subintervalCovered θ₀ θ₁ θ₂ θ₃ k j then
      sortedSubintervalLink Eva Evb θ₀ θ₁ θ₂ θ₃ j (hcount j) else 1
  have hz : z ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ by
    by_cases h : subintervalCovered θ₀ θ₁ θ₂ θ₃ k j
    · simp only [h, ↓reduceIte]; exact hne j
    · simp only [h, ↓reduceIte]; exact one_ne_zero
  have hprod_star : (∏ j : Fin 3,
      if subintervalCovered θ₀ θ₁ θ₂ θ₃ k j then
        sortedSubintervalLink Evb Eva θ₀ θ₁ θ₂ θ₃ j (hcount j).symm else 1) = star z := by
    dsimp only [z]; rw [star_prod]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    by_cases h : subintervalCovered θ₀ θ₁ θ₂ θ₃ k j
    · simp only [h, ↓reduceIte]; exact sortedSubintervalLink_swap_vertices Eva Evb _ _ _ _ j _
    · simp only [h, ↓reduceIte, star_one]
  let s : ℝ := Real.sign (![θ₀, θ₁, θ₂, θ₃] k - ![θ₀, θ₁, θ₂, θ₃] (k + 1))
  have hstar_eq : star z = ((‖z‖ ^ 2 : ℝ) : ℂ) * z⁻¹ :=
    (eq_mul_inv_iff_mul_eq₀ hz).mpr (by
      change starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ); rw [RCLike.conj_mul]; simp [sq])
  have hnorm_pos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hz)
  have hlhs : complexUnitPow
      (modifiedFourCubeLink Evb Eva θ₀ θ₁ θ₂ θ₃ (fun j ↦ (hcount j).symm) k) (-1) =
      complexUnitPow (star z) (-s) := by
    rw [modifiedFourCubeLink_def, hprod_star, complexUnitPow_neg_one, ← complexUnitPow_neg]
  have hrhs : modifiedFourCubeLink Eva Evb θ₀ θ₁ θ₂ θ₃ hcount k = complexUnitPow z s := rfl
  rw [hlhs, hrhs, hstar_eq, complexUnitPow_mul, complexUnitPow_inv]
  rcases lt_trichotomy s 0 with hs | hs | hs
  · refine ⟨‖z‖ ^ 2, hnorm_pos, ?_⟩
    rw [complexUnitPow_of_pos (neg_pos.mpr hs), complexUnitPow_of_pos (neg_pos.mpr hs),
      complexUnitPow_of_neg hs]
  · exact ⟨1, zero_lt_one, by simp [hs]⟩
  · refine ⟨(‖z‖ ^ 2)⁻¹, inv_pos.mpr hnorm_pos, ?_⟩
    rw [complexUnitPow_of_neg (neg_lt_zero.mpr hs), complexUnitPow_of_neg (neg_lt_zero.mpr hs),
      complexUnitPow_of_pos hs, inv_inv, Complex.ofReal_inv]

/-- The product of modified plaquette holonomies over the entire periodic cubic lattice is a
strictly positive real number. -/
theorem prod_modifiedPlaquetteHolonomy_pos
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (hcount : EdgeSortedCountCompatible E θ)
    (hne : ∀ (e : LatticeEdge Lx Ly Lz) (j : Fin 3),
      sortedSubintervalLink (E e.2) (E (stepPos e.1 e.2))
        (θ (edgeCube e 0)) (θ (edgeCube e 1)) (θ (edgeCube e 2)) (θ (edgeCube e 3))
        j (hcount e j) ≠ 0) :
    ∃ r : ℝ, 0 < r ∧
      (∏ p : LatticePlaquette Lx Ly Lz, modifiedPlaquetteHolonomy E θ hcount p) = (r : ℂ) := by
  have hedge : ∀ e : LatticeEdge Lx Ly Lz, ∃ r : ℝ, 0 < r ∧
      (∏ k : Fin 4, modifiedPlaquetteSideLink E θ hcount
        (plaquetteSideEquivEdgeIncidence.symm (e, k)).1
        (plaquetteSideEquivEdgeIncidence.symm (e, k)).2) = (r : ℂ) := fun e ↦ by
    obtain ⟨r₀, hr₀, hlink₀⟩ := modifiedFourCubeLink_reverse_proportional (E e.2)
      (E (stepPos e.1 e.2)) _ _ _ _ (hcount e) (hne e) 0
    obtain ⟨r₃, hr₃, hlink₃⟩ := modifiedFourCubeLink_reverse_proportional (E e.2)
      (E (stepPos e.1 e.2)) _ _ _ _ (hcount e) (hne e) 3
    refine ⟨r₀ * r₃, mul_pos hr₀ hr₃, ?_⟩
    rw [Fin.prod_univ_four]
    simp only [plaquetteSideEquivEdgeIncidence_symm_apply_zero,
      plaquetteSideEquivEdgeIncidence_symm_apply_one,
      plaquetteSideEquivEdgeIncidence_symm_apply_two,
      plaquetteSideEquivEdgeIncidence_symm_apply_three,
      modifiedPlaquetteSideLink_edgePlaquette_zero, modifiedPlaquetteSideLink_edgePlaquette_one,
      modifiedPlaquetteSideLink_edgePlaquette_two, modifiedPlaquetteSideLink_edgePlaquette_three,
      hlink₀, hlink₃]
    have hunit := prod_modifiedFourCubeLink_eq_one (E e.2) (E (stepPos e.1 e.2))
      _ _ _ _ (hcount e) (hne e)
    rw [Fin.prod_univ_four] at hunit
    set L := modifiedFourCubeLink (E e.2) (E (stepPos e.1 e.2))
      (θ (edgeCube e 0)) (θ (edgeCube e 1)) (θ (edgeCube e 2)) (θ (edgeCube e 3)) (hcount e)
    calc ((r₀ : ℂ) * L 0) * L 1 * L 2 * ((r₃ : ℂ) * L 3)
        = ((r₀ * r₃ : ℝ) : ℂ) * (L 0 * L 1 * L 2 * L 3) := by push_cast; ring
      _ = ((r₀ * r₃ : ℝ) : ℂ) := by rw [hunit, mul_one]
  choose re hre_pos hre_eq using hedge
  refine ⟨∏ e : LatticeEdge Lx Ly Lz, re e, Finset.prod_pos fun e _ ↦ hre_pos e, ?_⟩
  have hprod_p : (∏ p : LatticePlaquette Lx Ly Lz, modifiedPlaquetteHolonomy E θ hcount p) =
      ∏ x : LatticePlaquette Lx Ly Lz × Fin 4, modifiedPlaquetteSideLink E θ hcount x.1 x.2 := by
    conv_rhs => rw [Fintype.prod_prod_type]
    exact Finset.prod_congr rfl fun p _ ↦ by
      simp only [modifiedPlaquetteHolonomy_def, Fin.prod_univ_four]; ring
  rw [hprod_p]
  calc (∏ x : LatticePlaquette Lx Ly Lz × Fin 4, modifiedPlaquetteSideLink E θ hcount x.1 x.2)
      = ∏ y : LatticeEdge Lx Ly Lz × Fin 4, modifiedPlaquetteSideLink E θ hcount
          (plaquetteSideEquivEdgeIncidence.symm y).1 (plaquetteSideEquivEdgeIncidence.symm y).2 :=
        Fintype.prod_equiv plaquetteSideEquivEdgeIncidence _ _ (fun _ ↦ by simp)
    _ = ∏ e : LatticeEdge Lx Ly Lz, ∏ k : Fin 4, modifiedPlaquetteSideLink E θ hcount
          (plaquetteSideEquivEdgeIncidence.symm (e, k)).1
          (plaquetteSideEquivEdgeIncidence.symm (e, k)).2 := Fintype.prod_prod_type _
    _ = ∏ e : LatticeEdge Lx Ly Lz, (re e : ℂ) := Finset.prod_congr rfl fun e _ ↦ hre_eq e
    _ = ((∏ e : LatticeEdge Lx Ly Lz, re e : ℝ) : ℂ) := (Complex.ofReal_prod _ _).symm

/-- Exponential quantization identity $\exp(2\pi i W_3^{\mathrm{dis}}[g]) = 1$ (Eq. (27)). -/
theorem exp_two_pi_I_mul_discreteWindingNumber_eq_one
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (hcount : EdgeSortedCountCompatible E θ)
    (hne : ∀ (e : LatticeEdge Lx Ly Lz) (j : Fin 3),
      sortedSubintervalLink (E e.2) (E (stepPos e.1 e.2))
        (θ (edgeCube e 0)) (θ (edgeCube e 1)) (θ (edgeCube e 2)) (θ (edgeCube e 3))
        j (hcount e j) ≠ 0) :
    Complex.exp (2 * Real.pi * Complex.I * discreteWindingNumber E θ hcount) = 1 := by
  obtain ⟨r, hr, hprod⟩ := prod_modifiedPlaquetteHolonomy_pos E θ hcount hne
  have hexp_sum : Complex.exp (Complex.I * ∑ p : LatticePlaquette Lx Ly Lz,
      (modifiedPlaquetteFlux E θ hcount p : ℂ)) = 1 := by
    have h1 : ((∏ p : LatticePlaquette Lx Ly Lz,
          ‖modifiedPlaquetteHolonomy E θ hcount p‖ : ℝ) : ℂ) *
        Complex.exp (Complex.I * ∑ p : LatticePlaquette Lx Ly Lz,
          (modifiedPlaquetteFlux E θ hcount p : ℂ)) =
        ∏ p : LatticePlaquette Lx Ly Lz, modifiedPlaquetteHolonomy E θ hcount p := by
      rw [Complex.ofReal_prod, Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [mul_comm Complex.I, modifiedPlaquetteFlux_def]
      exact Complex.norm_mul_exp_arg_mul_I (modifiedPlaquetteHolonomy E θ hcount p)
    have hnorm_eq : (∏ p : LatticePlaquette Lx Ly Lz,
        ‖modifiedPlaquetteHolonomy E θ hcount p‖) = r := by
      rw [← norm_prod, hprod, Complex.norm_real, Real.norm_of_nonneg hr.le]
    rw [hnorm_eq, hprod] at h1
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') (h1.trans (mul_one _).symm)
  have hpi : (2 : ℂ) * Real.pi ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  have harg_eq : (2 : ℂ) * Real.pi * Complex.I * discreteWindingNumber E θ hcount =
      Complex.I * ∑ p : LatticePlaquette Lx Ly Lz, (modifiedPlaquetteFlux E θ hcount p : ℂ) := by
    rw [discreteWindingNumber_def]; push_cast; field_simp [hpi]
  rw [harg_eq, hexp_sum]

/-- **Main Integer Quantization Theorem**: the discretized three-dimensional winding number
$W_3^{\mathrm{dis}}[g]$ is an exact integer (Eq. (27)). -/
theorem exists_int_discreteWindingNumber
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (hcount : EdgeSortedCountCompatible E θ)
    (hne : ∀ (e : LatticeEdge Lx Ly Lz) (j : Fin 3),
      sortedSubintervalLink (E e.2) (E (stepPos e.1 e.2))
        (θ (edgeCube e 0)) (θ (edgeCube e 1)) (θ (edgeCube e 2)) (θ (edgeCube e 3))
        j (hcount e j) ≠ 0) :
    ∃ n : ℤ, discreteWindingNumber E θ hcount = (n : ℝ) := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp
    (exp_two_pi_I_mul_discreteWindingNumber_eq_one E θ hcount hne)
  have htwo_pi_I : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  refine ⟨n, Complex.ofReal_injective (mul_left_cancel₀ htwo_pi_I ?_)⟩
  rw [hn]; push_cast; ring

/-! ### 5. Exact Agreement with Unmodified Fluxes When Adjacent Gaps Take at Most Two Values -/

theorem overlapMatrix_det_swap_angles {m : ℕ} (Eva Evb : VertexEigenframe N) (θ₁ θ₂ : ℝ)
    (ha : subCount Eva θ₁ θ₂ = m) (hb : subCount Evb θ₁ θ₂ = m)
    (ha' : subCount Eva θ₂ θ₁ = m) (hb' : subCount Evb θ₂ θ₁ = m) :
    (overlapMatrix Eva Evb θ₂ θ₁ ha' hb').det = (overlapMatrix Eva Evb θ₁ θ₂ ha hb).det := by
  congr 1; ext i j; simp only [overlapMatrix_apply, subEigenframeOf_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hemb : ∀ (F : VertexEigenframe N) (h₁ : subCount F θ₁ θ₂ = m) (h₂ : subCount F θ₂ θ₁ = m)
      (q : Fin m),
      (subIndices F θ₂ θ₁).orderEmbOfFin ((subCount_eq_card F θ₂ θ₁).trans h₂) q =
        (subIndices F θ₁ θ₂).orderEmbOfFin ((subCount_eq_card F θ₁ θ₂).trans h₁) q :=
    fun F h₁ h₂ q ↦ (congr_fun (Finset.orderEmbOfFin_unique ((subCount_eq_card F θ₂ θ₁).trans h₂)
      (f := (subIndices F θ₁ θ₂).orderEmbOfFin ((subCount_eq_card F θ₁ θ₂).trans h₁))
      (fun k ↦ by rw [subIndices_symm]; exact Finset.orderEmbOfFin_mem _ _ k)
      ((subIndices F θ₁ θ₂).orderEmbOfFin ((subCount_eq_card F θ₁ θ₂).trans h₁)).strictMono) q).symm
  rw [hemb Eva ha ha' j, hemb Evb hb hb' i]

/-- When the four cube gap angles $(\theta_0, \theta_1, \theta_2, \theta_3)$ take at most two
distinct values, there is no nested eigenframe ambiguity and `modifiedFourCubeLink` coincides
with `unmodifiedLink` for every $k \in \{0, 1, 2, 3\}$. -/
theorem modifiedFourCubeLink_eq_unmodifiedLink_of_two_gaps
    (Eva Evb : VertexEigenframe N) (θ₀ θ₁ θ₂ θ₃ : ℝ)
    (htwo : ∃ α β : ℝ, ∀ k : Fin 4, ![θ₀, θ₁, θ₂, θ₃] k = α ∨ ![θ₀, θ₁, θ₂, θ₃] k = β)
    (hcount : ∀ j : Fin 3, SortedSubCountEq Eva Evb θ₀ θ₁ θ₂ θ₃ j) (k : Fin 4) {m : ℕ}
    (ha : subCount Eva (![θ₀, θ₁, θ₂, θ₃] k) (![θ₀, θ₁, θ₂, θ₃] (k + 1)) = m)
    (hb : subCount Evb (![θ₀, θ₁, θ₂, θ₃] k) (![θ₀, θ₁, θ₂, θ₃] (k + 1)) = m) :
    modifiedFourCubeLink Eva Evb θ₀ θ₁ θ₂ θ₃ hcount k =
      unmodifiedLink Eva Evb (![θ₀, θ₁, θ₂, θ₃] k) (![θ₀, θ₁, θ₂, θ₃] (k + 1)) ha hb := by
  let φ : Fin 4 → ℝ := ![θ₀, θ₁, θ₂, θ₃]
  by_cases hφ : φ k = φ (k + 1)
  · simp [modifiedFourCubeLink_def, unmodifiedLink_def, φ, hφ]
  · let a := min (φ k) (φ (k + 1))
    let b := max (φ k) (φ (k + 1))
    have hab : a < b := by
      rcases lt_or_gt_of_ne hφ with h | h
      · simpa [a, b, min_eq_left h.le, max_eq_right h.le] using h
      · simpa [a, b, min_eq_right h.le, max_eq_left h.le] using h
    have hmem_k : ∀ i : Fin 4, φ i = φ k ∨ φ i = φ (k + 1) := fun i ↦ by
      obtain ⟨α, β, hαβ⟩ := htwo
      rcases hαβ k with hk | hk <;> rcases hαβ (k + 1) with hk1 | hk1 <;>
        rcases hαβ i with hi | hi <;> simp_all [φ]
    have hmem : ∀ i : Fin 4, φ i = a ∨ φ i = b := fun i ↦ by
      rcases le_total (φ k) (φ (k + 1)) with hle | hle
      · simpa [a, b, min_eq_left hle, max_eq_right hle] using hmem_k i
      · simpa [a, b, min_eq_right hle, max_eq_left hle] using (hmem_k i).symm
    let s : Fin 4 → ℝ := sortFourAngles θ₀ θ₁ θ₂ θ₃
    have hs_mem : ∀ i : Fin 4, s i = a ∨ s i = b := fun i ↦ by
      obtain ⟨r, hr⟩ := sortFourAngles_mem_range θ₀ θ₁ θ₂ θ₃ i
      dsimp only [s]; rw [hr]; exact hmem r
    have hcov_all : ∀ j : Fin 3, subintervalCovered θ₀ θ₁ θ₂ θ₃ k j := fun j ↦ by
      rw [subintervalCovered_iff]; change a ≤ s j.castSucc ∧ s j.succ ≤ b
      exact ⟨by rcases hs_mem j.castSucc with h | h <;> linarith,
        by rcases hs_mem j.succ with h | h <;> linarith⟩
    have hs0 : s 0 = a := by
      obtain ⟨i₀, hi₀⟩ := (exists_sortFourAngles_eq_iff θ₀ θ₁ θ₂ θ₃ a).mpr
        (by rcases min_choice (φ k) (φ (k + 1)) with h | h
            · exact ⟨k, h.symm⟩
            · exact ⟨k + 1, h.symm⟩)
      have h0le : s 0 ≤ s i₀ := sortFourAngles_mono θ₀ θ₁ θ₂ θ₃ (Fin.zero_le i₀)
      rcases hs_mem 0 with h0 | h0; · exact h0
      · exfalso; change s i₀ = a at hi₀; linarith
    have hs3 : s 3 = b := by
      obtain ⟨i₁, hi₁⟩ := (exists_sortFourAngles_eq_iff θ₀ θ₁ θ₂ θ₃ b).mpr
        (by rcases max_choice (φ k) (φ (k + 1)) with h | h
            · exact ⟨k, h.symm⟩
            · exact ⟨k + 1, h.symm⟩)
      have hle3 : s i₁ ≤ s 3 := sortFourAngles_mono θ₀ θ₁ θ₂ θ₃ (Fin.le_last i₁)
      rcases hs_mem 3 with h3 | h3
      · exfalso; change s i₁ = b at hi₁; linarith
      · exact h3
    have hdet_eq : ∀ (j : Fin 3), s j.castSucc = a ∧ s j.succ = b →
        sortedSubintervalLink Eva Evb θ₀ θ₁ θ₂ θ₃ j (hcount j) =
          (overlapMatrix Eva Evb (φ k) (φ (k + 1)) ha hb).det := by
      intro j hj; rw [sortedSubintervalLink_def]
      have haux : ∀ (φ₁ φ₂ : ℝ) (_h₁ : sortFourAngles θ₀ θ₁ θ₂ θ₃ j.castSucc = φ₁)
          (_h₂ : sortFourAngles θ₀ θ₁ θ₂ θ₃ j.succ = φ₂) {m' : ℕ}
          (ha' : subCount Eva φ₁ φ₂ = m') (hb' : subCount Evb φ₁ φ₂ = m'),
          (overlapMatrix Eva Evb (sortFourAngles θ₀ θ₁ θ₂ θ₃ j.castSucc)
            (sortFourAngles θ₀ θ₁ θ₂ θ₃ j.succ) rfl (hcount j).symm).det =
          (overlapMatrix Eva Evb φ₁ φ₂ ha' hb').det := by rintro φ₁ φ₂ rfl rfl m' rfl hb'; rfl
      rcases le_total (φ k) (φ (k + 1)) with hle | hle
      · exact haux _ _ (hj.1.trans (min_eq_left hle)) (hj.2.trans (max_eq_right hle)) ha hb
      · exact (haux _ _ (hj.1.trans (min_eq_right hle)) (hj.2.trans (max_eq_left hle))
            ((subCount_symm Eva _ _).trans ha) ((subCount_symm Evb _ _).trans hb)).trans
          (overlapMatrix_det_swap_angles Eva Evb (φ (k + 1)) (φ k) _ _ ha hb).symm
    have hprod_eq : (∏ j : Fin 3,
        if subintervalCovered θ₀ θ₁ θ₂ θ₃ k j then
          sortedSubintervalLink Eva Evb θ₀ θ₁ θ₂ θ₃ j (hcount j) else 1) =
        (overlapMatrix Eva Evb (φ k) (φ (k + 1)) ha hb).det := by
      simp only [hcov_all, ↓reduceIte, Fin.prod_univ_three]
      rcases hs_mem 1 with hs1 | hs1 <;> rcases hs_mem 2 with hs2 | hs2
      · rw [sortedSubintervalLink_eq_one_of_eq Eva Evb _ _ _ _ 0 _ (hs0.trans hs1.symm),
          sortedSubintervalLink_eq_one_of_eq Eva Evb _ _ _ _ 1 _ (hs1.trans hs2.symm),
          hdet_eq 2 ⟨hs2, hs3⟩, one_mul, one_mul]
      · rw [sortedSubintervalLink_eq_one_of_eq Eva Evb _ _ _ _ 0 _ (hs0.trans hs1.symm),
          sortedSubintervalLink_eq_one_of_eq Eva Evb _ _ _ _ 2 _ (hs2.trans hs3.symm),
          hdet_eq 1 ⟨hs1, hs2⟩, one_mul, mul_one]
      · exfalso; linarith [show s 1 ≤ s 2 from sortFourAngles_mono θ₀ θ₁ θ₂ θ₃ (by decide)]
      · rw [sortedSubintervalLink_eq_one_of_eq Eva Evb _ _ _ _ 1 _ (hs1.trans hs2.symm),
          sortedSubintervalLink_eq_one_of_eq Eva Evb _ _ _ _ 2 _ (hs2.trans hs3.symm),
          hdet_eq 0 ⟨hs0, hs1⟩, mul_one, mul_one]
    rw [modifiedFourCubeLink_def, unmodifiedLink_def, hprod_eq]

private lemma unmodifiedLink_congr_params {m : ℕ} {Eva Evb Eva' Evb' : VertexEigenframe N}
    {θ₁ θ₂ θ₁' θ₂' : ℝ} (hEa : Eva = Eva') (hEb : Evb = Evb')
    (hθ₁ : θ₁ = θ₁') (hθ₂ : θ₂ = θ₂')
    {ha : subCount Eva θ₁ θ₂ = m} {hb : subCount Evb θ₁ θ₂ = m}
    {ha' : subCount Eva' θ₁' θ₂' = m} {hb' : subCount Evb' θ₁' θ₂' = m} :
    unmodifiedLink Eva Evb θ₁ θ₂ ha hb = unmodifiedLink Eva' Evb' θ₁' θ₂' ha' hb' := by
  subst hEa hEb hθ₁ hθ₂; rfl

private lemma complexUnitPow_unmodifiedLink_neg_one {m : ℕ} (Eva Evb : VertexEigenframe N)
    (θ₁ θ₂ : ℝ) (ha : subCount Eva θ₁ θ₂ = m) (hb : subCount Evb θ₁ θ₂ = m)
    (ha' : subCount Eva θ₂ θ₁ = m) (hb' : subCount Evb θ₂ θ₁ = m) :
    complexUnitPow (unmodifiedLink Eva Evb θ₁ θ₂ ha hb) (-1) =
      unmodifiedLink Eva Evb θ₂ θ₁ ha' hb' := by
  rw [unmodifiedLink_def, unmodifiedLink_def, complexUnitPow_neg_one, ← complexUnitPow_neg,
    show -Real.sign (θ₁ - θ₂) = Real.sign (θ₂ - θ₁) by rw [← neg_sub θ₂ θ₁, Real.sign_neg, neg_neg],
    overlapMatrix_det_swap_angles Eva Evb θ₁ θ₂ ha hb ha' hb']

private lemma modifiedPlaquetteSideLink_symm_eq_unmodifiedLink_of_two_gaps
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (htwo : ∀ e : LatticeEdge Lx Ly Lz,
      ∃ α β : ℝ, ∀ k : Fin 4, θ (edgeCube e k) = α ∨ θ (edgeCube e k) = β)
    (hcount : EdgeSortedCountCompatible E θ) (m : LatticePlaquette Lx Ly Lz → ℕ)
    (hm : ∀ (p : LatticePlaquette Lx Ly Lz) (a : Fin 4),
      subCount (E (plaquetteVertex p a)) (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) = m p)
    (e : LatticeEdge Lx Ly Lz) (k : Fin 4) :
    let pa := plaquetteSideEquivEdgeIncidence.symm (e, k)
    modifiedPlaquetteSideLink E θ hcount pa.1 pa.2 =
      unmodifiedLink (E (plaquetteVertex pa.1 pa.2)) (E (plaquetteVertex pa.1 (pa.2 + 1)))
        (θ (plaquettePosCube pa.1)) (θ (plaquetteNegCube pa.1))
        (hm pa.1 pa.2) (hm pa.1 (pa.2 + 1)) := by
  obtain ⟨α, β, hαβ⟩ := htwo e
  have htwo_vec : ∃ α β : ℝ, ∀ r : Fin 4,
      ![θ (edgeCube e 0), θ (edgeCube e 1), θ (edgeCube e 2), θ (edgeCube e 3)] r = α ∨
      ![θ (edgeCube e 0), θ (edgeCube e 1), θ (edgeCube e 2), θ (edgeCube e 3)] r = β :=
    ⟨α, β, fun r ↦ by fin_cases r <;> [exact hαβ 0; exact hαβ 1; exact hαβ 2; exact hαβ 3]⟩
  have hv : (plaquetteVertex (edgePlaquette e 0) 3 = stepPos e.1 e.2 ∧
      plaquetteVertex (edgePlaquette e 0) 0 = e.2) ∧
      (plaquetteVertex (edgePlaquette e 1) 0 = e.2 ∧
      plaquetteVertex (edgePlaquette e 1) 1 = stepPos e.1 e.2) ∧
      (plaquetteVertex (edgePlaquette e 2) 1 = e.2 ∧
      plaquetteVertex (edgePlaquette e 2) 2 = stepPos e.1 e.2) ∧
      (plaquetteVertex (edgePlaquette e 3) 2 = stepPos e.1 e.2 ∧
      plaquetteVertex (edgePlaquette e 3) 3 = e.2) := by
    rcases e with ⟨d, v⟩; fin_cases d <;> simp
  fin_cases k
  · rw [show (⟨0, by omega⟩ : Fin 4) = 0 from rfl]
    dsimp only; simp only [plaquetteSideEquivEdgeIncidence_symm_apply_zero, Fin.reduceAdd]
    rw [modifiedPlaquetteSideLink_edgePlaquette_zero]
    have hc := edgePlaquette_cubes_zero e
    have ha0 := hc.1 ▸ hc.2 ▸ hv.1.1 ▸ hm (edgePlaquette e 0) 3
    have hb0 := hc.1 ▸ hc.2 ▸ hv.1.2 ▸ hm (edgePlaquette e 0) 0
    rw [modifiedFourCubeLink_eq_unmodifiedLink_of_two_gaps _ _ _ _ _ _ htwo_vec
      (fun j ↦ (hcount e j).symm) 0 ((subCount_symm _ _ _).trans ha0)
      ((subCount_symm _ _ _).trans hb0)]
    exact (complexUnitPow_unmodifiedLink_neg_one _ _ _ _ _ _ ha0 hb0).trans
      (unmodifiedLink_congr_params (congr_arg E hv.1.1.symm) (congr_arg E hv.1.2.symm)
        (congr_arg θ hc.1.symm) (congr_arg θ hc.2.symm))
  · rw [show (⟨1, by omega⟩ : Fin 4) = 1 from rfl]
    dsimp only; simp only [plaquetteSideEquivEdgeIncidence_symm_apply_one, Fin.reduceAdd]
    rw [modifiedPlaquetteSideLink_edgePlaquette_one]
    have hc := edgePlaquette_cubes_one e
    exact (modifiedFourCubeLink_eq_unmodifiedLink_of_two_gaps _ _ _ _ _ _ htwo_vec (hcount e) 1
        (hc.1 ▸ hc.2 ▸ hv.2.1.1 ▸ hm (edgePlaquette e 1) 0)
        (hc.1 ▸ hc.2 ▸ hv.2.1.2 ▸ hm (edgePlaquette e 1) 1)).trans
      (unmodifiedLink_congr_params (congr_arg E hv.2.1.1.symm) (congr_arg E hv.2.1.2.symm)
        (congr_arg θ hc.1.symm) (congr_arg θ hc.2.symm))
  · rw [show (⟨2, by omega⟩ : Fin 4) = 2 from rfl]
    dsimp only; simp only [plaquetteSideEquivEdgeIncidence_symm_apply_two, Fin.reduceAdd]
    rw [modifiedPlaquetteSideLink_edgePlaquette_two]
    have hc := edgePlaquette_cubes_two e
    exact (modifiedFourCubeLink_eq_unmodifiedLink_of_two_gaps _ _ _ _ _ _ htwo_vec (hcount e) 2
        (hc.1 ▸ hc.2 ▸ hv.2.2.1.1 ▸ hm (edgePlaquette e 2) 1)
        (hc.1 ▸ hc.2 ▸ hv.2.2.1.2 ▸ hm (edgePlaquette e 2) 2)).trans
      (unmodifiedLink_congr_params (congr_arg E hv.2.2.1.1.symm) (congr_arg E hv.2.2.1.2.symm)
        (congr_arg θ hc.1.symm) (congr_arg θ hc.2.symm))
  · rw [show (⟨3, by omega⟩ : Fin 4) = 3 from rfl]
    dsimp only; simp only [plaquetteSideEquivEdgeIncidence_symm_apply_three, Fin.reduceAdd]
    rw [modifiedPlaquetteSideLink_edgePlaquette_three]
    have hc := edgePlaquette_cubes_three e
    have ha3 := hc.1 ▸ hc.2 ▸ hv.2.2.2.1 ▸ hm (edgePlaquette e 3) 2
    have hb3 := hc.1 ▸ hc.2 ▸ hv.2.2.2.2 ▸ hm (edgePlaquette e 3) 3
    rw [modifiedFourCubeLink_eq_unmodifiedLink_of_two_gaps _ _ _ _ _ _ htwo_vec
      (fun j ↦ (hcount e j).symm) 3 ((subCount_symm _ _ _).trans ha3)
      ((subCount_symm _ _ _).trans hb3)]
    exact (complexUnitPow_unmodifiedLink_neg_one _ _ _ _ _ _ ha3 hb3).trans
      (unmodifiedLink_congr_params (congr_arg E hv.2.2.2.1.symm) (congr_arg E hv.2.2.2.2.symm)
        (congr_arg θ hc.1.symm) (congr_arg θ hc.2.symm))

/-- When the four adjacent cube gap angles on every edge take at most two distinct values, every
modified plaquette side link coincides with the corresponding unmodified `unmodifiedLink` along
that plaquette side. -/
theorem modifiedPlaquetteSideLink_eq_unmodifiedLink_of_two_gaps
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (htwo : ∀ e : LatticeEdge Lx Ly Lz,
      ∃ α β : ℝ, ∀ k : Fin 4, θ (edgeCube e k) = α ∨ θ (edgeCube e k) = β)
    (hcount : EdgeSortedCountCompatible E θ) (m : LatticePlaquette Lx Ly Lz → ℕ)
    (hm : ∀ (p : LatticePlaquette Lx Ly Lz) (a : Fin 4),
      subCount (E (plaquetteVertex p a)) (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) = m p)
    (p : LatticePlaquette Lx Ly Lz) (a : Fin 4) :
    modifiedPlaquetteSideLink E θ hcount p a =
      unmodifiedLink (E (plaquetteVertex p a)) (E (plaquetteVertex p (a + 1)))
        (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) (hm p a) (hm p (a + 1)) := by
  obtain ⟨⟨e, k⟩, hek⟩ := plaquetteSideEquivEdgeIncidence.symm.surjective (p, a)
  rcases Prod.mk.inj hek with ⟨rfl, rfl⟩
  exact modifiedPlaquetteSideLink_symm_eq_unmodifiedLink_of_two_gaps E θ htwo hcount m hm e k

/-- When the four adjacent cube gap angles on every edge take at most two distinct values, the
modified plaquette flux $\tilde \Phi_p$ coincides with the unmodified plaquette flux
$\Phi_p = \mathrm{Arg}[e^{i A_{v_3 v_0 \to p}} e^{i A_{v_2 v_3 \to p}} e^{i A_{v_1 v_2 \to p}}
e^{i A_{v_0 v_1 \to p}}]$ on every plaquette $p$. -/
theorem modifiedPlaquetteFlux_eq_unmodified_of_two_gaps
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (htwo : ∀ e : LatticeEdge Lx Ly Lz,
      ∃ α β : ℝ, ∀ k : Fin 4, θ (edgeCube e k) = α ∨ θ (edgeCube e k) = β)
    (hcount : EdgeSortedCountCompatible E θ) (m : LatticePlaquette Lx Ly Lz → ℕ)
    (hm : ∀ (p : LatticePlaquette Lx Ly Lz) (a : Fin 4),
      subCount (E (plaquetteVertex p a)) (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) = m p)
    (p : LatticePlaquette Lx Ly Lz) :
    modifiedPlaquetteFlux E θ hcount p =
      Complex.arg
        (unmodifiedLink (E (plaquetteVertex p 3)) (E (plaquetteVertex p 0))
          (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) (hm p 3) (hm p 0) *
        unmodifiedLink (E (plaquetteVertex p 2)) (E (plaquetteVertex p 3))
          (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) (hm p 2) (hm p 3) *
        unmodifiedLink (E (plaquetteVertex p 1)) (E (plaquetteVertex p 2))
          (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) (hm p 1) (hm p 2) *
        unmodifiedLink (E (plaquetteVertex p 0)) (E (plaquetteVertex p 1))
          (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) (hm p 0) (hm p 1)) := by
  have hs := modifiedPlaquetteSideLink_eq_unmodifiedLink_of_two_gaps E θ htwo hcount m hm p
  rw [modifiedPlaquetteFlux_def, modifiedPlaquetteHolonomy_def, hs 3, hs 2, hs 1, hs 0]; rfl

/-- When the four adjacent cube gap angles on every edge take at most two distinct values, the
modified discrete winding number $W_3^{\mathrm{dis}}[g]$ equals the unmodified plaquette flux
sum $\frac{1}{2\pi} \sum_p \Phi_p$. -/
theorem discreteWindingNumber_eq_unmodified_of_two_gaps
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (htwo : ∀ e : LatticeEdge Lx Ly Lz,
      ∃ α β : ℝ, ∀ k : Fin 4, θ (edgeCube e k) = α ∨ θ (edgeCube e k) = β)
    (hcount : EdgeSortedCountCompatible E θ) (m : LatticePlaquette Lx Ly Lz → ℕ)
    (hm : ∀ (p : LatticePlaquette Lx Ly Lz) (a : Fin 4),
      subCount (E (plaquetteVertex p a)) (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) = m p) :
    discreteWindingNumber E θ hcount =
      (1 / (2 * Real.pi)) *
        ∑ p : LatticePlaquette Lx Ly Lz,
          Complex.arg
            (unmodifiedLink (E (plaquetteVertex p 3)) (E (plaquetteVertex p 0))
              (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) (hm p 3) (hm p 0) *
            unmodifiedLink (E (plaquetteVertex p 2)) (E (plaquetteVertex p 3))
              (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) (hm p 2) (hm p 3) *
            unmodifiedLink (E (plaquetteVertex p 1)) (E (plaquetteVertex p 2))
              (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) (hm p 1) (hm p 2) *
            unmodifiedLink (E (plaquetteVertex p 0)) (E (plaquetteVertex p 1))
              (θ (plaquettePosCube p)) (θ (plaquetteNegCube p)) (hm p 0) (hm p 1)) := by
  rw [discreteWindingNumber_def]; congr 1; refine Finset.sum_congr rfl fun p _ ↦ ?_
  exact modifiedPlaquetteFlux_eq_unmodified_of_two_gaps E θ htwo hcount m hm p

/-! ### 6. Continuity / Mesh-Fineness Criterion for `EdgeSortedCountCompatible` -/

private lemma continuousOn_branchArg_unitCircle_avoid (φ : ℝ) :
    ContinuousOn (branchArg φ) {z : ℂ | ‖z‖ = 1 ∧ z ≠ Complex.exp (Complex.I * φ)} := by
  let c : ℂ := Complex.exp (-Complex.I * (φ + Real.pi))
  have hsub : {z : ℂ | ‖z‖ = 1 ∧ z ≠ Complex.exp (Complex.I * φ)} ⊆
      {z : ℂ | z ∉ branchCutRay φ} := fun _ hz ↦
    not_mem_branchCutRay_of_norm_eq_one hz.1 hz.2
  have hcont : ContinuousOn
      (fun z : ℂ ↦ Complex.arg (z * c) + (φ + Real.pi)) {z : ℂ | z ∉ branchCutRay φ} := by
    refine ContinuousOn.add ?_ continuousOn_const
    exact Complex.continuousOn_arg.comp (continuous_id.mul continuous_const).continuousOn
      fun _ hz ↦ mul_exp_neg_I_mem_slitPlane hz
  refine (hcont.congr fun z hz ↦ branchArg_eq_arg_mul_exp_add hz).mono hsub

private lemma branchArg_lt_iff_mem_Ioo {a b : ℝ} (ha₀ : 0 ≤ a) (hab : a ≤ b) (hb₂ : b < 2 * Real.pi)
    {z : ℂ} (hz₀ : ‖z‖ = 1) (hza : z ≠ Complex.exp (Complex.I * a)) :
    branchArg a z < b ↔ a < branchArg 0 z ∧ branchArg 0 z < b := by
  have hne : branchArg 0 z ≠ a := by
    intro heq
    apply hza
    have hpol := norm_mul_exp_I_mul_branchArg z 0
    rw [hz₀, Complex.ofReal_one, one_mul, heq] at hpol
    exact hpol.symm
  by_cases hlt : a < branchArg 0 z
  · rw [branchArg_eq_branchArg_zero_of_le ha₀ hlt.le]
    exact ⟨fun h ↦ ⟨hlt, h⟩, fun h ↦ h.2⟩
  · have hlt0 : branchArg 0 z < a := lt_of_le_of_ne (not_lt.mp hlt) hne
    rw [branchArg_eq_branchArg_zero_add_two_pi_of_lt (hab.trans_lt hb₂) hlt0]
    have hge0 : 0 ≤ branchArg 0 z := (branchArg_zero_mem_Ico z).1
    constructor
    · intro h; exfalso; linarith
    · intro h; exfalso; exact hlt h.1

private lemma subCount_eq_of_continuous_eigvals {N : ℕ} (Eva Evb : VertexEigenframe N)
    {a b : ℝ} (ha₀ : 0 ≤ a) (hab : a ≤ b) (hb₂ : b < 2 * Real.pi)
    (lamE : Fin N → ℝ → ℂ) (hcont : ∀ n, Continuous (lamE n))
    (hnorm : ∀ n s, ‖lamE n s‖ = 1)
    (h0 : ∀ n, lamE n 0 = Eva.eigval n) (h1 : ∀ n, lamE n 1 = Evb.eigval n)
    (havoid : ∀ n, ∀ s ∈ Set.Icc (0 : ℝ) 1,
      lamE n s ≠ Complex.exp (Complex.I * a) ∧ lamE n s ≠ Complex.exp (Complex.I * b)) :
    subCount Eva a b = subCount Evb a b := by
  by_cases heq : a = b
  · subst heq; simp
  · have hmem_a (n : Fin N) :
        n ∈ subIndices Eva a b ↔ branchArg a (Eva.eigval n) < b := by
      rw [mem_subIndices, min_eq_left hab, max_eq_right hab]
      exact (branchArg_lt_iff_mem_Ioo ha₀ hab hb₂ (Eva.eigval_norm_one n)
        (h0 n ▸ (havoid n 0 ⟨le_rfl, zero_le_one⟩).1)).symm
    have hmem_b (n : Fin N) :
        n ∈ subIndices Evb a b ↔ branchArg a (Evb.eigval n) < b := by
      rw [mem_subIndices, min_eq_left hab, max_eq_right hab]
      exact (branchArg_lt_iff_mem_Ioo ha₀ hab hb₂ (Evb.eigval_norm_one n)
        (h1 n ▸ (havoid n 1 ⟨zero_le_one, le_rfl⟩).1)).symm
    have hcongr_fin : subIndices Eva a b = subIndices Evb a b := by
      ext n
      rw [hmem_a n, hmem_b n, ← h0 n, ← h1 n]
      let f : ℝ → ℝ := fun s ↦ branchArg a (lamE n s)
      have hf_cont : ContinuousOn f (Set.Icc (0 : ℝ) 1) :=
        (continuousOn_branchArg_unitCircle_avoid a).comp (hcont n).continuousOn
          fun s hs ↦ ⟨hnorm n s, (havoid n s hs).1⟩
      have hf_ne : ∀ s ∈ Set.Icc (0 : ℝ) 1, f s ≠ b := by
        intro s hs hfb
        apply (havoid n s hs).2
        have hpol := norm_mul_exp_I_mul_branchArg (lamE n s) a
        rw [hnorm n s, Complex.ofReal_one, one_mul] at hpol
        change Complex.exp (Complex.I * f s) = lamE n s at hpol
        rw [hfb] at hpol
        exact hpol.symm
      constructor
      · intro hlt0
        by_contra hnot
        have hge1 : b ≤ f 1 := not_lt.mp hnot
        have hle1 : b < f 1 := lt_of_le_of_ne hge1 (Ne.symm (hf_ne 1 ⟨zero_le_one, le_rfl⟩))
        obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc zero_le_one hf_cont ⟨hlt0.le, hle1.le⟩
        exact hf_ne s hs hfs
      · intro hlt1
        by_contra hnot
        have hge0 : b ≤ f 0 := not_lt.mp hnot
        have hle0 : b < f 0 := lt_of_le_of_ne hge0 (Ne.symm (hf_ne 0 ⟨le_rfl, zero_le_one⟩))
        obtain ⟨s, hs, hfs⟩ := intermediate_value_Icc' zero_le_one hf_cont ⟨hlt1.le, hle0.le⟩
        exact hf_ne s hs hfs
    rw [← subCount_eq_card, ← subCount_eq_card, hcongr_fin]

/-- **Continuity / Mesh-Fineness Criterion for `EdgeSortedCountCompatible`**: if every cube gap
angle lies in $[0, 2\pi)$ and along every lattice edge $e = (v_a \to v_b)$ there exists a
continuous unit-circle eigenvalue family $\lambda_n(s)$ ($s \in [0, 1]$) interpolating between
`E v_a` and `E v_b` without crossing any of the four adjacent cube gap rays $e^{i\theta_{c_m(e)}}$
($m \in \{0, 1, 2, 3\}$), then `EdgeSortedCountCompatible E θ` holds automatically — even when
eigenvalues cross $1$ and reorder between $v_a$ and $v_b$. -/
theorem edgeSortedCountCompatible_of_continuous_eigvals
    (E : LatticeVertex Lx Ly Lz → VertexEigenframe N) (θ : LatticeVertex Lx Ly Lz → ℝ)
    (hθ : ∀ c : LatticeVertex Lx Ly Lz, 0 ≤ θ c ∧ θ c < 2 * Real.pi)
    (hcont : ∀ e : LatticeEdge Lx Ly Lz, ∃ lamE : Fin N → ℝ → ℂ,
      (∀ n : Fin N, Continuous (lamE n)) ∧
      (∀ (n : Fin N) (s : ℝ), ‖lamE n s‖ = 1) ∧
      (∀ n : Fin N, lamE n 0 = (E e.2).eigval n) ∧
      (∀ n : Fin N, lamE n 1 = (E (stepPos e.1 e.2)).eigval n) ∧
      (∀ (n : Fin N), ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ m : Fin 4,
        lamE n s ≠ Complex.exp (Complex.I * θ (edgeCube e m)))) :
    EdgeSortedCountCompatible E θ := by
  intro e j
  obtain ⟨lamE, hlam_cont, hlam_norm, hlam_0, hlam_1, hlam_avoid⟩ := hcont e
  set θ₀ := θ (edgeCube e 0)
  set θ₁ := θ (edgeCube e 1)
  set θ₂ := θ (edgeCube e 2)
  set θ₃ := θ (edgeCube e 3)
  set a := sortFourAngles θ₀ θ₁ θ₂ θ₃ j.castSucc
  set b := sortFourAngles θ₀ θ₁ θ₂ θ₃ j.succ
  obtain ⟨ma, hma⟩ := sortFourAngles_mem_range θ₀ θ₁ θ₂ θ₃ j.castSucc
  obtain ⟨mb, hmb⟩ := sortFourAngles_mem_range θ₀ θ₁ θ₂ θ₃ j.succ
  have ha_eq : a = θ (edgeCube e ma) := by
    dsimp [a]; rw [hma]; fin_cases ma <;> rfl
  have hb_eq : b = θ (edgeCube e mb) := by
    dsimp [b]; rw [hmb]; fin_cases mb <;> rfl
  have ha₀ : 0 ≤ a := ha_eq ▸ (hθ (edgeCube e ma)).1
  have hab : a ≤ b := sortFourAngles_mono θ₀ θ₁ θ₂ θ₃ (Fin.castSucc_le_succ j)
  have hb₂ : b < 2 * Real.pi := hb_eq ▸ (hθ (edgeCube e mb)).2
  refine subCount_eq_of_continuous_eigvals (E e.2) (E (stepPos e.1 e.2)) ha₀ hab hb₂
    lamE hlam_cont hlam_norm hlam_0 hlam_1 fun n s hs ↦ ?_
  change lamE n s ≠ Complex.exp (Complex.I * a) ∧ lamE n s ≠ Complex.exp (Complex.I * b)
  rw [ha_eq, hb_eq]
  exact ⟨hlam_avoid n s hs ma, hlam_avoid n s hs mb⟩

end LatticeModified

end Papers.arxiv_2403_05291
