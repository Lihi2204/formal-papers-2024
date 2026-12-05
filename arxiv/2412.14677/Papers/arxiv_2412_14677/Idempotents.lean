module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Acus, A. Dargys, "Clifford geometric
   algebra: Real and complex spinor data tables", arXiv:2412.14677 (v1),
   https://arxiv.org/abs/2412.14677. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Tactic.NoncommRing
public import Papers.arxiv_2412_14677.Defs
public import TauCeti.RingTheory.Idempotents.Matrix
public import TauCeti.RingTheory.Idempotents.Primitive.Basic

/-!
# Mutually Annihilating Idempotent Cubes, Division-Ring Corners, and Monomial Matrices

This module proves the general ring-theoretic and matrix-theoretic foundations from Sections I
and III of A. Acus and A. Dargys, `arXiv:2412.14677v1`, formalized under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2412_14677.completeOrthogonalIdempotents_involutionCube`: any $k$ pairwise
  commuting involutions $u_0, \dots, u_{k-1}$ in a ring with invertible $2$ generate $2^k$
  mutually annihilating idempotents summing to $1$.
* `Papers.arxiv_2412_14677.iSup_span_involutionCube_eq_top` and
  `Papers.arxiv_2412_14677.iSupIndep_span_involutionCube`: internal direct-sum decomposition
  of the ambient ring into the $2^k$ left ideals $R P_\varepsilon$.
* `Papers.arxiv_2412_14677.isPrimitiveIdempotent_iff_minimal_order`: equivalence between
  primitive idempotents (not a sum of two nonzero annihilating idempotents) and minimal nonzero
  idempotents under $e_2 \le e_1 \iff e_1 e_2 = e_2 e_1 = e_2$.
* `Papers.arxiv_2412_14677.isPrimitiveIdempotent_matE`,
  `Papers.arxiv_2412_14677.mem_span_matE_iff_col_eq_zero`, and
  `Papers.arxiv_2412_14677.cornerRingEquivOfMapMatE`: over any division ring $D$, the diagonal
  matrix unit $E_{jj}$ is a primitive idempotent whose left ideal consists strictly of matrices
  supported in column $j$ and whose corner ring $E_{jj} M_d(D) E_{jj}$ is ring-isomorphic to $D$.
* `Papers.arxiv_2412_14677.monoMat_mul_monoMat`,
  `Papers.arxiv_2412_14677.monoMat_sq_eq_smul_one`,
  `Papers.arxiv_2412_14677.monoMat_anticomm`, and
  `Papers.arxiv_2412_14677.monoMat_conjTranspose_eq`: exact multiplication, involution,
  anticommutation, and Hermitian adjoint laws for row-monomial matrices.

## Source correspondence

* `AlgebraicSpinors.tex` Section I (`\label{definitions}`, lines 182–216, 242–259): idempotents,
  primitive and minimal idempotents, mutually annihilating idempotent cubes, minimal left ideals,
  and corner division rings.
* `AlgebraicSpinors.tex` Section III (`\label{realGAspinors}`, lines 383–406): corner division
  ring types ($\mathbb{R}, \mathbb{C}, \mathbb{H}$), column support of minimal left ideals, and
  quaternion unit conventions.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_14677

open scoped Matrix ComplexConjugate Quaternion

/-! ### Elementary idempotent factors and $2^k$ commuting-involution cubes -/

private lemma commute_two_left {R : Type*} [Ring R] (x : R) : Commute (2 : R) x := by
  rw [← one_add_one_eq_two]
  exact (Commute.one_left x).add_left (Commute.one_left x)

/-- If $u^2 = 1$, then $\frac{1}{2}(1 \pm u)$ is an idempotent element. -/
theorem isIdempotentElem_involutionFactor {R : Type*} [Ring R] [Invertible (2 : R)]
    {u : R} (hu : u * u = 1) (b : Bool) :
    IsIdempotentElem (involutionFactor u b) := by
  have hcomm : Commute (⅟(2 : R)) u := Commute.invOf_left (commute_two_left u)
  rw [IsIdempotentElem]
  cases b
  · rw [involutionFactor_false]
    have h1 : (1 - u) * ⅟(2 : R) = ⅟(2 : R) * (1 - u) :=
      ((Commute.one_left _).sub_left hcomm.symm).eq
    have h2 : (1 - u) * (1 - u) = (2 : R) * (1 - u) := by
      calc (1 - u) * (1 - u) = 1 - u - u + u * u := by noncomm_ring
        _ = 1 - u - u + 1 := by rw [hu]
        _ = (1 + 1) * (1 - u) := by noncomm_ring
        _ = (2 : R) * (1 - u) := by rw [one_add_one_eq_two]
    calc (⅟(2 : R) * (1 - u)) * (⅟(2 : R) * (1 - u))
        = ⅟(2 : R) * ((1 - u) * ⅟(2 : R)) * (1 - u) := by noncomm_ring
      _ = ⅟(2 : R) * (⅟(2 : R) * ((1 - u) * (1 - u))) := by rw [h1]; noncomm_ring
      _ = ⅟(2 : R) * ((⅟(2 : R) * (2 : R)) * (1 - u)) := by rw [h2]; noncomm_ring
      _ = ⅟(2 : R) * (1 - u) := by rw [invOf_mul_self, one_mul]
  · rw [involutionFactor_true]
    have h1 : (1 + u) * ⅟(2 : R) = ⅟(2 : R) * (1 + u) :=
      ((Commute.one_left _).add_left hcomm.symm).eq
    have h2 : (1 + u) * (1 + u) = (2 : R) * (1 + u) := by
      calc (1 + u) * (1 + u) = 1 + u + u + u * u := by noncomm_ring
        _ = 1 + u + u + 1 := by rw [hu]
        _ = (1 + 1) * (1 + u) := by noncomm_ring
        _ = (2 : R) * (1 + u) := by rw [one_add_one_eq_two]
    calc (⅟(2 : R) * (1 + u)) * (⅟(2 : R) * (1 + u))
        = ⅟(2 : R) * ((1 + u) * ⅟(2 : R)) * (1 + u) := by noncomm_ring
      _ = ⅟(2 : R) * (⅟(2 : R) * ((1 + u) * (1 + u))) := by rw [h1]; noncomm_ring
      _ = ⅟(2 : R) * ((⅟(2 : R) * (2 : R)) * (1 + u)) := by rw [h2]; noncomm_ring
      _ = ⅟(2 : R) * (1 + u) := by rw [invOf_mul_self, one_mul]

/-- Opposite-sign factors $\frac{1}{2}(1 + u)$ and $\frac{1}{2}(1 - u)$ annihilate each other
whenever $u^2 = 1$. -/
theorem involutionFactor_mul_of_ne {R : Type*} [Ring R] [Invertible (2 : R)]
    {u : R} (hu : u * u = 1) {b₁ b₂ : Bool} (hb : b₁ ≠ b₂) :
    involutionFactor u b₁ * involutionFactor u b₂ = 0 := by
  have hcomm : Commute (⅟(2 : R)) u := Commute.invOf_left (commute_two_left u)
  cases b₁ <;> cases b₂
  · exact absurd rfl hb
  · simp only [involutionFactor_false, involutionFactor_true]
    have h1 : (1 - u) * ⅟(2 : R) = ⅟(2 : R) * (1 - u) :=
      ((Commute.one_left _).sub_left hcomm.symm).eq
    have h2 : (1 - u) * (1 + u) = 0 := by
      calc (1 - u) * (1 + u) = 1 - u * u := by noncomm_ring
        _ = 0 := by rw [hu, sub_self]
    calc (⅟(2 : R) * (1 - u)) * (⅟(2 : R) * (1 + u))
        = ⅟(2 : R) * ((1 - u) * ⅟(2 : R)) * (1 + u) := by noncomm_ring
      _ = ⅟(2 : R) * (⅟(2 : R) * ((1 - u) * (1 + u))) := by rw [h1]; noncomm_ring
      _ = 0 := by rw [h2, mul_zero, mul_zero]
  · simp only [involutionFactor_true, involutionFactor_false]
    have h1 : (1 + u) * ⅟(2 : R) = ⅟(2 : R) * (1 + u) :=
      ((Commute.one_left _).add_left hcomm.symm).eq
    have h2 : (1 + u) * (1 - u) = 0 := by
      calc (1 + u) * (1 - u) = 1 - u * u := by noncomm_ring
        _ = 0 := by rw [hu, sub_self]
    calc (⅟(2 : R) * (1 + u)) * (⅟(2 : R) * (1 - u))
        = ⅟(2 : R) * ((1 + u) * ⅟(2 : R)) * (1 - u) := by noncomm_ring
      _ = ⅟(2 : R) * (⅟(2 : R) * ((1 + u) * (1 - u))) := by rw [h1]; noncomm_ring
      _ = 0 := by rw [h2, mul_zero, mul_zero]
  · exact absurd rfl hb

/-- Complementary elementary idempotent factors sum to $1$:
$\frac{1}{2}(1 + u) + \frac{1}{2}(1 - u) = 1$. -/
theorem involutionFactor_true_add_false {R : Type*} [Ring R] [Invertible (2 : R)] (u : R) :
    involutionFactor u true + involutionFactor u false = 1 := by
  simp only [involutionFactor_true, involutionFactor_false]
  have hsum : (1 + u) + (1 - u) = (2 : R) := by
    calc (1 + u) + (1 - u) = (1 : R) + 1 := by noncomm_ring
      _ = (2 : R) := one_add_one_eq_two
  calc ⅟(2 : R) * (1 + u) + ⅟(2 : R) * (1 - u)
      = ⅟(2 : R) * ((1 + u) + (1 - u)) := (mul_add _ _ _).symm
    _ = ⅟(2 : R) * (2 : R) := by rw [hsum]
    _ = 1 := invOf_mul_self (2 : R)

private lemma commute_involutionFactor {R : Type*} [Ring R] [Invertible (2 : R)]
    {u v : R} (huv : Commute u v) (b₁ b₂ : Bool) :
    Commute (involutionFactor u b₁) (involutionFactor v b₂) := by
  rw [involutionFactor_def, involutionFactor_def]
  have hsign : Commute (if b₁ then u else -u) (if b₂ then v else -v) := by
    cases b₁ <;> cases b₂ <;> simp [huv, huv.neg_left, huv.neg_right]
  have h1 : Commute (1 + if b₁ then u else -u) (1 + if b₂ then v else -v) :=
    (Commute.one_left _).add_left ((Commute.one_right _).add_right hsign)
  have h2l : Commute (⅟(2 : R)) (1 + if b₂ then v else -v) :=
    Commute.invOf_left (commute_two_left _)
  have h2r : Commute (1 + if b₁ then u else -u) (⅟(2 : R)) :=
    (Commute.invOf_left (commute_two_left _)).symm
  exact (Commute.refl (⅟(2 : R))).mul_right h2l |>.mul_left (h2r.mul_right h1)

private lemma involutionCube_succ {R : Type*} [Ring R] [Invertible (2 : R)] {k : ℕ}
    (u : Fin (k + 1) → R) (ε : Fin (k + 1) → Bool) :
    involutionCube u ε =
      involutionFactor (u 0) (ε 0) * involutionCube (fun j ↦ u j.succ) (fun j ↦ ε j.succ) := by
  rw [involutionCube_def, involutionCube_def, List.finRange_succ, List.map_cons, List.prod_cons,
    List.map_map]
  rfl

private lemma commute_involutionFactor_cube {R : Type*} [Ring R] [Invertible (2 : R)] {k : ℕ}
    {w : R} {u : Fin k → R} (hw : ∀ j, Commute w (u j)) (b : Bool) (ε : Fin k → Bool) :
    Commute (involutionFactor w b) (involutionCube u ε) := by
  induction k with
  | zero =>
    rw [involutionCube_zero]
    exact Commute.one_right _
  | succ k ih =>
    rw [involutionCube_succ]
    exact (commute_involutionFactor (hw 0) b (ε 0)).mul_right
      (ih (fun j ↦ hw j.succ) (fun j ↦ ε j.succ))

/-- Any $k$ pairwise commuting involutions $u_0, \dots, u_{k-1}$ ($u_j^2 = 1$) generate a
complete orthogonal family of $2^k$ mutually annihilating idempotents summing to $1$. -/
theorem completeOrthogonalIdempotents_involutionCube {R : Type*} [Ring R] [Invertible (2 : R)]
    {k : ℕ} {u : Fin k → R} (hsq : ∀ i, u i * u i = 1)
    (hcomm : Pairwise fun i j ↦ Commute (u i) (u j)) :
    CompleteOrthogonalIdempotents (involutionCube u) := by
  rw [CompleteOrthogonalIdempotents.iff_ortho_complete]
  induction k with
  | zero =>
    refine ⟨fun ε₁ ε₂ hne ↦ absurd (Subsingleton.elim ε₁ ε₂) hne, ?_⟩
    simp [Finset.univ_unique]
  | succ k ih =>
    have hcomm' : Pairwise fun i j : Fin k ↦ Commute (u i.succ) (u j.succ) :=
      fun i j hij ↦ hcomm (mt Fin.succ_inj.mp hij)
    obtain ⟨hortho, hsum⟩ := ih (fun j ↦ hsq j.succ) hcomm'
    have h0comm : ∀ j : Fin k, Commute (u 0) (u j.succ) :=
      fun j ↦ hcomm (Fin.succ_ne_zero j).symm
    refine ⟨fun ε₁ ε₂ hne ↦ ?_, ?_⟩
    · dsimp only
      rw [involutionCube_succ, involutionCube_succ]
      have hc : Commute (involutionFactor (u 0) (ε₂ 0))
          (involutionCube (fun j ↦ u j.succ) (fun j ↦ ε₁ j.succ)) :=
        commute_involutionFactor_cube h0comm (ε₂ 0) (fun j ↦ ε₁ j.succ)
      calc involutionFactor (u 0) (ε₁ 0) *
            involutionCube (fun j ↦ u j.succ) (fun j ↦ ε₁ j.succ) *
            (involutionFactor (u 0) (ε₂ 0) *
              involutionCube (fun j ↦ u j.succ) (fun j ↦ ε₂ j.succ))
          = involutionFactor (u 0) (ε₁ 0) *
              (involutionCube (fun j ↦ u j.succ) (fun j ↦ ε₁ j.succ) *
                involutionFactor (u 0) (ε₂ 0)) *
              involutionCube (fun j ↦ u j.succ) (fun j ↦ ε₂ j.succ) := by noncomm_ring
        _ = (involutionFactor (u 0) (ε₁ 0) * involutionFactor (u 0) (ε₂ 0)) *
              (involutionCube (fun j ↦ u j.succ) (fun j ↦ ε₁ j.succ) *
                involutionCube (fun j ↦ u j.succ) (fun j ↦ ε₂ j.succ)) := by
            rw [hc.symm.eq]; noncomm_ring
        _ = 0 := by
          by_cases h0 : ε₁ 0 = ε₂ 0
          · have htail : (fun j : Fin k ↦ ε₁ j.succ) ≠ (fun j : Fin k ↦ ε₂ j.succ) := by
              intro ht
              apply hne
              ext i
              exact Fin.cases h0 (congrFun ht) i
            rw [hortho htail, mul_zero]
          · rw [involutionFactor_mul_of_ne (hsq 0) h0, zero_mul]
    · have heq : (∑ ε : Fin (k + 1) → Bool, involutionCube u ε) =
          ∑ b : Bool, ∑ ε' : Fin k → Bool,
            involutionFactor (u 0) b * involutionCube (fun j ↦ u j.succ) ε' := by
        rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k + 1) ↦ Bool))
          (fun ε ↦ involutionCube u ε), Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun ε' _ ↦ ?_
        rw [involutionCube_succ]
        simp
      rw [heq]
      simp_rw [← Finset.mul_sum, hsum, mul_one, Fintype.sum_bool, involutionFactor_true_add_false]

/-- Every member $P_\varepsilon$ of the commuting-involution cube is idempotent ($P_\varepsilon^2 =
P_\varepsilon$). -/
theorem isIdempotentElem_involutionCube {R : Type*} [Ring R] [Invertible (2 : R)]
    {k : ℕ} {u : Fin k → R} (hsq : ∀ i, u i * u i = 1)
    (hcomm : Pairwise fun i j ↦ Commute (u i) (u j)) (ε : Fin k → Bool) :
    IsIdempotentElem (involutionCube u ε) :=
  (completeOrthogonalIdempotents_involutionCube hsq hcomm).idem ε

/-- Distinct sign choices in the commuting-involution cube are mutually annihilating. -/
theorem involutionCube_mul_of_ne {R : Type*} [Ring R] [Invertible (2 : R)]
    {k : ℕ} {u : Fin k → R} (hsq : ∀ i, u i * u i = 1)
    (hcomm : Pairwise fun i j ↦ Commute (u i) (u j))
    {ε₁ ε₂ : Fin k → Bool} (hne : ε₁ ≠ ε₂) :
    involutionCube u ε₁ * involutionCube u ε₂ = 0 :=
  (completeOrthogonalIdempotents_involutionCube hsq hcomm).ortho hne

/-- The $2^k$ idempotents in the commuting-involution cube sum to $1$. -/
theorem sum_involutionCube {R : Type*} [Ring R] [Invertible (2 : R)]
    {k : ℕ} {u : Fin k → R} (hsq : ∀ i, u i * u i = 1)
    (hcomm : Pairwise fun i j ↦ Commute (u i) (u j)) :
    ∑ ε : Fin k → Bool, involutionCube u ε = 1 :=
  (completeOrthogonalIdempotents_involutionCube hsq hcomm).complete

/-- The left ideals $R P_\varepsilon$ generated by a complete orthogonal family of idempotents
span the entire ring $R$. -/
theorem iSup_span_involutionCube_eq_top {R : Type*} [Ring R] [Invertible (2 : R)]
    {k : ℕ} {u : Fin k → R} (hsq : ∀ i, u i * u i = 1)
    (hcomm : Pairwise fun i j ↦ Commute (u i) (u j)) :
    (⨆ ε : Fin k → Bool, (Ideal.span {involutionCube u ε} : Ideal R)) = ⊤ := by
  rw [eq_top_iff]
  intro r _
  have hr : r = ∑ ε : Fin k → Bool, r * involutionCube u ε := by
    rw [← Finset.mul_sum, sum_involutionCube hsq hcomm, mul_one]
  rw [hr]
  refine Submodule.sum_mem _ fun ε _ ↦ Submodule.mem_iSup_of_mem ε ?_
  rw [TauCeti.mem_span_singleton_iff_mul_eq_self (isIdempotentElem_involutionCube hsq hcomm ε),
    mul_assoc, (isIdempotentElem_involutionCube hsq hcomm ε).eq]

/-- The $2^k$ left ideals $R P_\varepsilon$ generated by the commuting-involution cube are
mutually independent (forming an internal direct sum). -/
theorem iSupIndep_span_involutionCube {R : Type*} [Ring R] [Invertible (2 : R)]
    {k : ℕ} {u : Fin k → R} (hsq : ∀ i, u i * u i = 1)
    (hcomm : Pairwise fun i j ↦ Commute (u i) (u j)) :
    iSupIndep fun ε : Fin k → Bool ↦ (Ideal.span {involutionCube u ε} : Ideal R) := by
  rw [iSupIndep_def]
  intro ε
  rw [disjoint_iff]
  ext x
  simp only [Submodule.mem_inf, Submodule.mem_bot]
  refine ⟨fun ⟨hxε, hxs⟩ ↦ ?_, fun hx ↦ by simp [hx]⟩
  have hx1 : x * involutionCube u ε = x :=
    (TauCeti.mem_span_singleton_iff_mul_eq_self
      (isIdempotentElem_involutionCube hsq hcomm ε)).mp hxε
  have hzero : ∀ y ∈ ⨆ (δ) (_ : δ ≠ ε), (Ideal.span {involutionCube u δ} : Ideal R),
      y * involutionCube u ε = 0 := by
    intro y hy
    induction hy using Submodule.iSup_induction' with
    | mem δ z hz =>
      induction hz using Submodule.iSup_induction' with
      | mem hne w hw =>
        have hw1 : w * involutionCube u δ = w :=
          (TauCeti.mem_span_singleton_iff_mul_eq_self
            (isIdempotentElem_involutionCube hsq hcomm δ)).mp hw
        rw [← hw1, mul_assoc, involutionCube_mul_of_ne hsq hcomm hne, mul_zero]
      | zero => simp
      | add z₁ z₂ _ _ h₁ h₂ => rw [add_mul, h₁, h₂, add_zero]
    | zero => simp
    | add y₁ y₂ _ _ h₁ h₂ => rw [add_mul, h₁, h₂, add_zero]
  rw [← hx1, hzero x hxs]

/-- An idempotent $e$ in a ring $R$ is primitive (`TauCeti.IsPrimitiveIdempotent`, i.e., nonzero
and not a sum of two nonzero orthogonal idempotents) if and only if it is minimal among all
nonzero idempotents under $f \le e \iff e f = f \text{ and } f e = f$ (`AlgebraicSpinors.tex`
lines 189–191). -/
theorem isPrimitiveIdempotent_iff_minimal_order {R : Type*} [Ring R] {e : R} :
    TauCeti.IsPrimitiveIdempotent e ↔
      IsIdempotentElem e ∧ e ≠ 0 ∧
        ∀ f : R, IsIdempotentElem f → f ≠ 0 → IdempotentOrderLE f e → f = e := by
  rw [TauCeti.isPrimitiveIdempotent_iff_eq_zero_or_eq]
  refine ⟨fun ⟨he, h0, h⟩ ↦ ⟨he, h0, fun f hf hf0 hle ↦ ?_⟩,
    fun ⟨he, h0, h⟩ ↦ ⟨he, h0, fun f hf hef hfe ↦ ?_⟩⟩
  · obtain ⟨hef, hfe⟩ := idempotentOrderLE_iff.mp hle
    exact (h f hf hef hfe).resolve_left hf0
  · by_cases hf0 : f = 0
    · exact Or.inl hf0
    · exact Or.inr (h f hf hf0 (idempotentOrderLE_iff.mpr ⟨hef, hfe⟩))

/-! ### Quaternion unit identities -/

@[simp] theorem quatQ1_mul_self : quatQ1 * quatQ1 = -1 := by
  ext <;> simp [quatQ1_def]

@[simp] theorem quatQ2_mul_self : quatQ2 * quatQ2 = -1 := by
  ext <;> simp [quatQ2_def]

@[simp] theorem quatQ3_mul_self : quatQ3 * quatQ3 = -1 := by
  ext <;> simp [quatQ3_def]

@[simp] theorem quatQ1_mul_quatQ2 : quatQ1 * quatQ2 = quatQ3 := by
  ext <;> simp [quatQ1_def, quatQ2_def, quatQ3_def]

@[simp] theorem quatQ2_mul_quatQ1 : quatQ2 * quatQ1 = -quatQ3 := by
  ext <;> simp [quatQ1_def, quatQ2_def, quatQ3_def]

@[simp] theorem quatQ2_mul_quatQ3 : quatQ2 * quatQ3 = quatQ1 := by
  ext <;> simp [quatQ1_def, quatQ2_def, quatQ3_def]

@[simp] theorem quatQ3_mul_quatQ2 : quatQ3 * quatQ2 = -quatQ1 := by
  ext <;> simp [quatQ1_def, quatQ2_def, quatQ3_def]

@[simp] theorem quatQ3_mul_quatQ1 : quatQ3 * quatQ1 = quatQ2 := by
  ext <;> simp [quatQ1_def, quatQ2_def, quatQ3_def]

@[simp] theorem quatQ1_mul_quatQ3 : quatQ1 * quatQ3 = -quatQ2 := by
  ext <;> simp [quatQ1_def, quatQ2_def, quatQ3_def]

@[simp] theorem star_quatQ1 : star quatQ1 = -quatQ1 := by
  ext <;> simp [quatQ1_def]

@[simp] theorem star_quatQ2 : star quatQ2 = -quatQ2 := by
  ext <;> simp [quatQ2_def]

@[simp] theorem star_quatQ3 : star quatQ3 = -quatQ3 := by
  ext <;> simp [quatQ3_def]

/-- Expansion of any real quaternion into the standard basis $1, q_1, q_2, q_3$. -/
theorem quat_eq_basis (q : ℍ[ℝ]) :
    q = algebraMap ℝ ℍ[ℝ] q.re + q.imI • quatQ1 + q.imJ • quatQ2 + q.imK • quatQ3 := by
  ext <;> simp [quatQ1_def, quatQ2_def, quatQ3_def]

/-! ### Row-monomial matrix algebra and fast Clifford relation checks -/

/-- Every row-monomial matrix is the sum of its row-indexed matrix units. -/
theorem sum_single_eq_monoMat {d : ℕ} {K : Type*} [AddCommMonoid K]
    (σ : Fin d → Fin d) (c : Fin d → K) :
    (∑ r : Fin d, Matrix.single r (σ r) (c r)) = monoMat σ c := by
  ext r s
  rw [Matrix.sum_apply, monoMat_apply]
  rw [Finset.sum_eq_single r]
  · simp [Matrix.single_apply, eq_comm]
  · intro b _ hbr
    simp [hbr]
  · intro hr
    exact absurd (Finset.mem_univ r) hr

theorem smul_matE {d : ℕ} {K : Type*} [Semiring K] (a : K) (i j : Fin d) :
    a • (matE i j : Matrix (Fin d) (Fin d) K) = Matrix.single i j a := by
  ext r c
  simp [matE_apply, Matrix.single_apply]

theorem neg_matE {d : ℕ} {K : Type*} [Ring K] (i j : Fin d) :
    -(matE i j : Matrix (Fin d) (Fin d) K) = Matrix.single i j (-1) := by
  ext r c
  rw [Matrix.neg_apply, matE_apply, Matrix.single_apply]
  split_ifs <;> simp

/-- Product of two row-monomial matrices composes their column maps and multiplies row scalars. -/
@[simp]
theorem monoMat_mul_monoMat {d : ℕ} {K : Type*} [NonUnitalNonAssocSemiring K]
    (σ₁ σ₂ : Fin d → Fin d) (c₁ c₂ : Fin d → K) :
    monoMat σ₁ c₁ * monoMat σ₂ c₂ =
      monoMat (σ₂ ∘ σ₁) (fun r ↦ c₁ r * c₂ (σ₁ r)) := by
  ext r s
  rw [Matrix.mul_apply, monoMat_apply, Finset.sum_eq_single (σ₁ r)]
  · simp
  · intro k _ hk
    simp [hk]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Scalar diagonal row-monomial matrix equals `a • 1`. -/
theorem monoMat_eq_smul_one {d : ℕ} {K : Type*} [Semiring K]
    {σ : Fin d → Fin d} {c : Fin d → K} {a : K}
    (hσ : ∀ r, σ r = r) (hc : ∀ r, c r = a) :
    monoMat σ c = a • (1 : Matrix (Fin d) (Fin d) K) := by
  ext r s
  simp [monoMat_apply, hσ r, hc r, Matrix.one_apply, eq_comm]

/-- Involution/square test for a row-monomial matrix: reduces $M^2 = a I_d$ to $d$ scalar checks. -/
theorem monoMat_sq_eq_smul_one {d : ℕ} {K : Type*} [Semiring K]
    {σ : Fin d → Fin d} {c : Fin d → K} {a : K}
    (hσ : ∀ r, σ (σ r) = r) (hc : ∀ r, c r * c (σ r) = a) :
    monoMat σ c * monoMat σ c = a • (1 : Matrix (Fin d) (Fin d) K) := by
  rw [monoMat_mul_monoMat]
  exact monoMat_eq_smul_one hσ hc

/-- Anticommutation test for two row-monomial matrices: reduces $M_1 M_2 + M_2 M_1 = 0$ to $d$
index and scalar checks. -/
theorem monoMat_anticomm {d : ℕ} {K : Type*} [Ring K]
    {σ₁ σ₂ : Fin d → Fin d} {c₁ c₂ : Fin d → K}
    (hσ : ∀ r, σ₂ (σ₁ r) = σ₁ (σ₂ r))
    (hc : ∀ r, c₁ r * c₂ (σ₁ r) + c₂ r * c₁ (σ₂ r) = 0) :
    monoMat σ₁ c₁ * monoMat σ₂ c₂ + monoMat σ₂ c₂ * monoMat σ₁ c₁ = 0 := by
  ext r s
  simp only [monoMat_mul_monoMat, Matrix.add_apply, monoMat_apply, Function.comp_apply,
    Matrix.zero_apply, ← hσ r]
  split_ifs
  · exact hc r
  · exact add_zero 0

/-- Conjugate-transpose symmetry/skew-symmetry test for an involutive row-monomial matrix. -/
theorem monoMat_conjTranspose_eq {d : ℕ} {R K : Type*} [CommSemiring R] [Semiring K]
    [StarRing K] [Algebra R K] {σ : Fin d → Fin d} {c : Fin d → K} {w : R}
    (hσ : ∀ r, σ (σ r) = r) (hc : ∀ r, star (c (σ r)) = w • c r) :
    (monoMat σ c)ᴴ = w • monoMat σ c := by
  ext r s
  rw [Matrix.conjTranspose_apply, Matrix.smul_apply, monoMat_apply, monoMat_apply]
  have hiff : r = σ s ↔ s = σ r := ⟨fun h ↦ by rw [h, hσ s], fun h ↦ by rw [h, hσ r]⟩
  by_cases hs : s = σ r
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (hiff.mpr hs) h,
      ite_eq_left_iff.mpr fun h ↦ absurd hs h, hs, hc r]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hiff.mp h) hs,
      ite_eq_right_iff.mpr fun h ↦ absurd h hs, star_zero, smul_zero]

/-- Trace of a row-monomial matrix sums its fixed-point diagonal entries. -/
theorem trace_monoMat {d : ℕ} {K : Type*} [AddCommMonoid K]
    (σ : Fin d → Fin d) (c : Fin d → K) :
    Matrix.trace (monoMat σ c) = ∑ r : Fin d, if r = σ r then c r else 0 := by
  simp [Matrix.trace, Matrix.diag, monoMat_apply]

/-! ### Division-ring diagonal matrix units: primitivity, column ideals, and corners -/

/-- Over any semiring $D$, the diagonal matrix unit $E_{jj}$ is an idempotent element. -/
theorem isIdempotentElem_matE {d : ℕ} {D : Type*} [NonAssocSemiring D] (j : Fin d) :
    IsIdempotentElem (matE j j : Matrix (Fin d) (Fin d) D) := by
  rw [matE_def]
  exact Matrix.isIdempotentElem_single_one j

/-- Over any division ring $D$, the diagonal matrix unit $E_{jj}$ is a primitive idempotent. -/
theorem isPrimitiveIdempotent_matE {d : ℕ} {D : Type*} [DivisionRing D] (j : Fin d) :
    TauCeti.IsPrimitiveIdempotent (matE j j : Matrix (Fin d) (Fin d) D) := by
  refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq (isIdempotentElem_matE j) ?_ ?_
  · intro h0
    have h1 : (matE j j : Matrix (Fin d) (Fin d) D) j j = 0 := by rw [h0]; rfl
    simp [matE_apply] at h1
  · intro f hf heff hfej
    have hmem : f ∈ Subsemigroup.corner (Matrix.single j j (1 : D)) := by
      rw [Subsemigroup.mem_corner_iff (Matrix.isIdempotentElem_single_one j), ← matE_def]
      exact ⟨heff, hfej⟩
    have hfsingle : Matrix.single j j (f j j) = f := Matrix.single_apply_eq_of_mem_corner hmem
    have hidem_d : f j j * f j j = f j j := by
      have hmul : (Matrix.single j j (f j j) * Matrix.single j j (f j j)) j j = f j j := by
        rw [hfsingle, hf.eq]
      simpa [Matrix.single_mul_single_same, Matrix.single_apply] using hmul
    by_cases hfj : f j j = 0
    · left
      rw [← hfsingle, hfj, Matrix.single_zero]
    · right
      have h1 : f j j = 1 := mul_left_cancel₀ hfj (hidem_d.trans (mul_one _).symm)
      rw [← hfsingle, h1, ← matE_def]

/-- In a product of rings, $(e, 0)$ is a primitive idempotent whenever $e$ is. -/
theorem isPrimitiveIdempotent_prod_fst {A B : Type*} [Ring A] [Ring B] {e : A}
    (he : TauCeti.IsPrimitiveIdempotent e) :
    TauCeti.IsPrimitiveIdempotent ((e, (0 : B)) : A × B) := by
  refine TauCeti.isPrimitiveIdempotent_of_eq_zero_or_eq
    (by ext <;> simp [he.isIdempotentElem.eq])
    (fun h ↦ he.ne_zero (congrArg Prod.fst h)) ?_
  rintro ⟨f₁, f₂⟩ hf hef hfe
  have hf₁ : IsIdempotentElem f₁ := congrArg Prod.fst hf.eq
  have hf₂0 : f₂ = 0 := by simpa using (congrArg Prod.snd hef).symm
  rcases he.eq_zero_or_eq hf₁ (congrArg Prod.fst hef) (congrArg Prod.fst hfe) with rfl | rfl
  · exact Or.inl (Prod.ext rfl hf₂0)
  · exact Or.inr (Prod.ext rfl hf₂0)

/-- The left ideal $M_d(D) E_{jj}$ generated by $E_{jj}$ consists precisely of matrices whose
nonzero entries lie in column $j$ (`AlgebraicSpinors.tex` Section III, item 3). -/
theorem mem_span_matE_iff_col_eq_zero {d : ℕ} {D : Type*} [Semiring D] (j : Fin d)
    (M : Matrix (Fin d) (Fin d) D) :
    M ∈ (Ideal.span {matE j j} : Ideal (Matrix (Fin d) (Fin d) D)) ↔
      ∀ r c : Fin d, c ≠ j → M r c = 0 := by
  rw [TauCeti.mem_span_singleton_iff_mul_eq_self (isIdempotentElem_matE j)]
  have hmul : ∀ r c : Fin d,
      (M * (matE j j : Matrix (Fin d) (Fin d) D)) r c = if c = j then M r j else 0 := by
    intro r c
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · by_cases hcj : c = j
      · subst hcj; simp [matE_apply]
      · simp [matE_apply, Ne.symm hcj, hcj]
    · intro k _ hkj
      simp [matE_apply, hkj.symm]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  refine ⟨fun h r c hcj ↦ ?_, fun h ↦ ?_⟩
  · have hrc := congrFun (congrFun h r) c
    rw [hmul r c, ite_eq_right_iff.mpr fun hc ↦ absurd hc hcj] at hrc
    exact hrc.symm
  · ext r c
    rw [hmul r c]
    by_cases hcj : c = j
    · subst hcj; simp
    · simp [hcj, h r c hcj]

/-- Pulling back a ring isomorphism $\rho : A \xrightarrow{\sim} M_d(D)$ that sends $P_1 \mapsto
E_{jj}$ identifies the corner ring $P_1 A P_1$ (`he.Corner`) with the division ring $D$. -/
def cornerRingEquivOfMapMatE {A D : Type*} [Ring A] [Ring D] {d : ℕ} (j : Fin d)
    (ρ : A ≃+* Matrix (Fin d) (Fin d) D) {P₁ : A} (he : IsIdempotentElem P₁)
    (hP₁ : ρ P₁ = matE j j) :
    he.Corner ≃+* D where
  toFun x := ρ x.1 j j
  invFun a := ⟨ρ.symm (Matrix.single j j a), by
    rw [Subsemigroup.mem_corner_iff he]
    constructor
    · apply ρ.injective
      rw [map_mul, ρ.apply_symm_apply, hP₁, matE_def, Matrix.single_mul_single_same, one_mul]
    · apply ρ.injective
      rw [map_mul, ρ.apply_symm_apply, hP₁, matE_def, Matrix.single_mul_single_same, mul_one]⟩
  left_inv x := Subtype.ext <| by
    apply ρ.injective
    rw [ρ.apply_symm_apply]
    have hx : ρ x.1 ∈ Subsemigroup.corner (Matrix.single j j (1 : D)) := by
      obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).mp x.2
      rw [Subsemigroup.mem_corner_iff (Matrix.isIdempotentElem_single_one j),
        ← matE_def, ← hP₁, ← map_mul, ← map_mul, hl, hr]
      exact ⟨rfl, rfl⟩
    exact Matrix.single_apply_eq_of_mem_corner hx
  right_inv a := by
    simp
  map_mul' x y := by
    have hxmem : ρ x.1 ∈ Subsemigroup.corner (Matrix.single j j (1 : D)) := by
      obtain ⟨hl, hr⟩ := (Subsemigroup.mem_corner_iff he).mp x.2
      rw [Subsemigroup.mem_corner_iff (Matrix.isIdempotentElem_single_one j),
        ← matE_def, ← hP₁, ← map_mul, ← map_mul, hl, hr]
      exact ⟨rfl, rfl⟩
    have hx : Matrix.single j j (ρ x.1 j j) = ρ x.1 :=
      Matrix.single_apply_eq_of_mem_corner hxmem
    change ρ (x.1 * y.1) j j = ρ x.1 j j * ρ y.1 j j
    rw [map_mul, ← hx, Matrix.mul_apply, Finset.sum_eq_single j]
    · intro k _ hkj; simp [Ne.symm hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  map_add' x y := by
    change ρ (x.1 + y.1) j j = ρ x.1 j j + ρ y.1 j j
    rw [map_add, Matrix.add_apply]

@[simp]
theorem cornerRingEquivOfMapMatE_apply {A D : Type*} [Ring A] [Ring D] {d : ℕ} (j : Fin d)
    (ρ : A ≃+* Matrix (Fin d) (Fin d) D) {P₁ : A} (he : IsIdempotentElem P₁)
    (hP₁ : ρ P₁ = matE j j) (x : he.Corner) :
    cornerRingEquivOfMapMatE j ρ he hP₁ x = ρ x.1 j j := by
  rfl

end Papers.arxiv_2412_14677
