module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sadmir Kudin, Enes Pasalic, Alexandr
   Polujan, Fengrong Zhang, "When does a bent concatenation not belong to the completed
   Maiorana-McFarland class?", arXiv:2404.16220 (v1), https://arxiv.org/abs/2404.16220. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_16220.FourConcatenation
public import Papers.arxiv_2404_16220.UniqueMSubspace
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Explicit Designs Outside $\mathcal{M}^\#$ via $g \Vert h \Vert g \Vert (h + 1)$

This module formalizes the Walsh–Hadamard dual bent criterion for four-function Boolean
concatenations and applies the $\mathcal{M}$-subspace classification to the secondary
construction $f = g \Vert h \Vert g \Vert (h + 1)$ for bent functions $g, h : \mathbb{F}_2^n \to
\mathbb{F}_2$.

## Main declarations

- `walshTransform_concat4`, `isBent_concat4_iff_dual_sum`: Walsh–Hadamard transform of a
  four-function concatenation and the dual bent condition $f_1^* + f_2^* + f_3^* + f_4^* = 1$.
- `bentDual_add_one`, `isBent_concat4_ghg_succ`: dual complementation and automatic bentness
  of $g \Vert h \Vert g \Vert (h + 1)$.
- `inCompletedMM_concat4_ghg_succ_iff`: characterization of
  $g \Vert h \Vert g \Vert (h + 1) \in \mathcal{M}^\#$ by the existence of a common
  $(n / 2)$-dimensional $\mathcal{M}$-subspace of $g$ and $h$.
- `concat4_ghg_succ_cond_a_b_implies_outsideMM`: conditions (a) and (b) of
  `not_inCompletedMM_concat4_iff` already force condition (c) for
  $g \Vert h \Vert g \Vert (h + 1)$.
- `not_inCompletedMM_concat4_ghg_succ_of_not_inCompletedMM`: explicit design outside
  $\mathcal{M}^\#$ whenever $g \notin \mathcal{M}^\#$.
- `finrank_isMSubspace_concat4_ghg_succ_lt`: strict dimension bound $< k + 1$ on
  $\mathcal{M}$-subspaces of $g \Vert h \Vert g \Vert (h + 1)$ when $g, h$ have max
  $\mathcal{M}$-subspace dimension $\le k$ and share no $k$-dimensional $\mathcal{M}$-subspace.
- `cor_r_ind_counterexample`, `not_inCompletedMM_concat4_ghg_succ_of_unique_msubspace_map_ne`:
  counterexample showing that invertibility of $A$ and $I + A$ does not prevent $A$ from fixing
  the unique $(n / 2)$-dimensional $\mathcal{M}$-subspace of $g$, together with the sharp iff
  condition $A(V) \neq V$.

## Source correspondence

Section 4.1 of Kudin–Pasalic–Polujan–Zhang (`arXiv:2404.16220v1`),
formalized under standard Lean axioms.

## Formalization Notes

In `arXiv:2404.16220v1`, the corollary claiming that for any bent Maiorana–McFarland function
$g$ with a unique $(n / 2)$-dimensional $\mathcal{M}$-subspace and any linear permutation $A$
with $I + A$ invertible, $g \Vert (g \circ A) \Vert g \Vert (g \circ A + 1)$ lies outside
$\mathcal{M}^\#$ is false: `cor_r_ind_counterexample` constructs an explicit $6$-variable
counterexample where $A$ fixes the unique $3$-dimensional $\mathcal{M}$-subspace of $g$ while
both $A$ and $I + A$ are invertible.
`not_inCompletedMM_concat4_ghg_succ_of_unique_msubspace_map_ne` provides the exact necessary
and sufficient condition $A(V) \neq V$.
-/

public section

namespace Papers.arxiv_2404_16220

open Finset
open scoped Matrix

/-! ### Walsh–Hadamard Transform and Dual Bent Condition for Four Concatenations -/

section DualBentConcat4

variable {n : ℕ}

private lemma eq_snoc_snoc (w : Fin (n + 2) → ZMod 2) :
    ∃ (z : Fin n → ZMod 2) (b₁ b₂ : ZMod 2), Fin.snoc (Fin.snoc z b₁) b₂ = w := by
  refine ⟨Fin.init (Fin.init w), (Fin.init w) (Fin.last n), w (Fin.last (n + 1)), ?_⟩
  rw [Fin.snoc_init_self, Fin.snoc_init_self]

private lemma dotProduct_snoc {m : ℕ} (u v : Fin m → ZMod 2) (a b : ZMod 2) :
    dotProduct (Fin.snoc u a) (Fin.snoc v b) = dotProduct u v + a * b := by
  simp [dotProduct, Fin.sum_univ_castSucc]

private lemma sum_zmod2_int (g : ZMod 2 → ℤ) : (∑ b : ZMod 2, g b) = g 0 + g 1 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
    Finset.sum_pair (by decide)]

/-- Walsh–Hadamard transform formula for a four-function concatenation
$f = f_1 \Vert f_2 \Vert f_3 \Vert f_4$ on $\mathbb{F}_2^{n+2}$. -/
theorem walshTransform_concat4 (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (ω : Fin n → ZMod 2) (c₁ c₂ : ZMod 2) :
    walshTransform (concat4 f₁ f₂ f₃ f₄) (Fin.snoc (Fin.snoc ω c₁) c₂) =
      walshTransform f₁ ω +
        (-1 : ℤ) ^ c₁.val * walshTransform f₂ ω +
        (-1 : ℤ) ^ c₂.val * walshTransform f₃ ω +
        (-1 : ℤ) ^ (c₁ + c₂).val * walshTransform f₄ ω := by
  let e : ((Fin n → ZMod 2) × (ZMod 2 × ZMod 2)) ≃ (Fin (n + 2) → ZMod 2) :=
    { toFun := fun p ↦ Fin.snoc (Fin.snoc p.1 p.2.1) p.2.2
      invFun := fun w ↦
        (Fin.init (Fin.init w), (Fin.init w) (Fin.last n), w (Fin.last (n + 1)))
      left_inv := fun ⟨z, b₁, b₂⟩ ↦ by simp
      right_inv := fun w ↦ by dsimp only; rw [Fin.snoc_init_self, Fin.snoc_init_self] }
  rw [walshTransform_def, ← Equiv.sum_comp e, Fintype.sum_prod_type, Finset.sum_comm]
  rw [Fintype.sum_prod_type]
  simp_rw [sum_zmod2_int]
  have h00 : (∑ z : Fin n → ZMod 2,
      (-1 : ℤ) ^ (concat4 f₁ f₂ f₃ f₄ (e (z, (0, 0))) +
        dotProduct (Fin.snoc (Fin.snoc ω c₁) c₂) (e (z, (0, 0)))).val) =
      walshTransform f₁ ω := by
    rw [walshTransform_def]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    change (-1 : ℤ) ^ (concat4 f₁ f₂ f₃ f₄ (Fin.snoc (Fin.snoc z 0) 0) +
      dotProduct (Fin.snoc (Fin.snoc ω c₁) c₂) (Fin.snoc (Fin.snoc z 0) 0)).val = _
    rw [concat4_snoc_zero_zero, dotProduct_snoc, dotProduct_snoc]
    simp
  have h10 : (∑ z : Fin n → ZMod 2,
      (-1 : ℤ) ^ (concat4 f₁ f₂ f₃ f₄ (e (z, (1, 0))) +
        dotProduct (Fin.snoc (Fin.snoc ω c₁) c₂) (e (z, (1, 0)))).val) =
      (-1 : ℤ) ^ c₁.val * walshTransform f₂ ω := by
    rw [walshTransform_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    change (-1 : ℤ) ^ (concat4 f₁ f₂ f₃ f₄ (Fin.snoc (Fin.snoc z 1) 0) +
      dotProduct (Fin.snoc (Fin.snoc ω c₁) c₂) (Fin.snoc (Fin.snoc z 1) 0)).val = _
    rw [concat4_snoc_one_zero, dotProduct_snoc, dotProduct_snoc]
    simp only [mul_one, mul_zero, add_zero]
    rw [show f₂ z + (dotProduct ω z + c₁) = c₁ + (f₂ z + dotProduct ω z) by ring,
      neg_one_pow_add_zmod2]
  have h01 : (∑ z : Fin n → ZMod 2,
      (-1 : ℤ) ^ (concat4 f₁ f₂ f₃ f₄ (e (z, (0, 1))) +
        dotProduct (Fin.snoc (Fin.snoc ω c₁) c₂) (e (z, (0, 1)))).val) =
      (-1 : ℤ) ^ c₂.val * walshTransform f₃ ω := by
    rw [walshTransform_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    change (-1 : ℤ) ^ (concat4 f₁ f₂ f₃ f₄ (Fin.snoc (Fin.snoc z 0) 1) +
      dotProduct (Fin.snoc (Fin.snoc ω c₁) c₂) (Fin.snoc (Fin.snoc z 0) 1)).val = _
    rw [concat4_snoc_zero_one, dotProduct_snoc, dotProduct_snoc]
    simp only [mul_zero, add_zero, mul_one]
    rw [show f₃ z + (dotProduct ω z + c₂) = c₂ + (f₃ z + dotProduct ω z) by ring,
      neg_one_pow_add_zmod2]
  have h11 : (∑ z : Fin n → ZMod 2,
      (-1 : ℤ) ^ (concat4 f₁ f₂ f₃ f₄ (e (z, (1, 1))) +
        dotProduct (Fin.snoc (Fin.snoc ω c₁) c₂) (e (z, (1, 1)))).val) =
      (-1 : ℤ) ^ (c₁ + c₂).val * walshTransform f₄ ω := by
    rw [walshTransform_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    change (-1 : ℤ) ^ (concat4 f₁ f₂ f₃ f₄ (Fin.snoc (Fin.snoc z 1) 1) +
      dotProduct (Fin.snoc (Fin.snoc ω c₁) c₂) (Fin.snoc (Fin.snoc z 1) 1)).val = _
    rw [concat4_snoc_one_one, dotProduct_snoc, dotProduct_snoc]
    simp only [mul_one]
    rw [show f₄ z + (dotProduct ω z + c₁ + c₂) = (c₁ + c₂) + (f₄ z + dotProduct ω z) by ring,
      neg_one_pow_add_zmod2]
  rw [h00, h01, h10, h11]
  ring

private lemma dual_sum_abs_eq_two_iff (d₁ d₂ d₃ d₄ : ZMod 2) :
    (∀ c₁ c₂ : ZMod 2,
      |(-1 : ℤ) ^ d₁.val +
        (-1 : ℤ) ^ c₁.val * (-1 : ℤ) ^ d₂.val +
        (-1 : ℤ) ^ c₂.val * (-1 : ℤ) ^ d₃.val +
        (-1 : ℤ) ^ (c₁ + c₂).val * (-1 : ℤ) ^ d₄.val| = 2) ↔
      d₁ + d₂ + d₃ + d₄ = 1 := by
  fin_cases d₁ <;> fin_cases d₂ <;> fin_cases d₃ <;> fin_cases d₄ <;> decide

/-- When $f_1, f_2, f_3, f_4 : \mathbb{F}_2^n \to \mathbb{F}_2$ are bent, the concatenation
$f_1 \Vert f_2 \Vert f_3 \Vert f_4$ is bent if and only if their duals satisfy
$f_1^* + f_2^* + f_3^* + f_4^* = 1$. -/
theorem isBent_concat4_iff_dual_sum
    {f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2}
    (hf₁ : IsBent f₁) (hf₂ : IsBent f₂) (hf₃ : IsBent f₃) (hf₄ : IsBent f₄) :
    IsBent (concat4 f₁ f₂ f₃ f₄) ↔
      ∀ ω : Fin n → ZMod 2,
        bentDual f₁ ω + bentDual f₂ ω + bentDual f₃ ω + bentDual f₄ ω = 1 := by
  have heven : Even (n + 2) := by
    rcases hf₁.1 with ⟨m, rfl⟩
    exact ⟨m + 1, by ring⟩
  have hdiv : (n + 2) / 2 = n / 2 + 1 := by omega
  have hpos : (0 : ℤ) < (2 : ℤ) ^ (n / 2) := by positivity
  have hchar : ∀ (ω : Fin n → ZMod 2) (c₁ c₂ : ZMod 2),
      |walshTransform (concat4 f₁ f₂ f₃ f₄) (Fin.snoc (Fin.snoc ω c₁) c₂)| =
        (2 : ℤ) ^ ((n + 2) / 2) ↔
      |(-1 : ℤ) ^ (bentDual f₁ ω).val +
        (-1 : ℤ) ^ c₁.val * (-1 : ℤ) ^ (bentDual f₂ ω).val +
        (-1 : ℤ) ^ c₂.val * (-1 : ℤ) ^ (bentDual f₃ ω).val +
        (-1 : ℤ) ^ (c₁ + c₂).val * (-1 : ℤ) ^ (bentDual f₄ ω).val| = 2 := by
    intro ω c₁ c₂
    rw [walshTransform_concat4,
      walshTransform_eq_two_pow_mul_bentDual hf₁ ω,
      walshTransform_eq_two_pow_mul_bentDual hf₂ ω,
      walshTransform_eq_two_pow_mul_bentDual hf₃ ω,
      walshTransform_eq_two_pow_mul_bentDual hf₄ ω, hdiv, pow_succ]
    have hfac :
        (2 : ℤ) ^ (n / 2) * (-1 : ℤ) ^ (bentDual f₁ ω).val +
          (-1 : ℤ) ^ c₁.val * ((2 : ℤ) ^ (n / 2) * (-1 : ℤ) ^ (bentDual f₂ ω).val) +
          (-1 : ℤ) ^ c₂.val * ((2 : ℤ) ^ (n / 2) * (-1 : ℤ) ^ (bentDual f₃ ω).val) +
          (-1 : ℤ) ^ (c₁ + c₂).val * ((2 : ℤ) ^ (n / 2) * (-1 : ℤ) ^ (bentDual f₄ ω).val) =
          (2 : ℤ) ^ (n / 2) *
            ((-1 : ℤ) ^ (bentDual f₁ ω).val +
              (-1 : ℤ) ^ c₁.val * (-1 : ℤ) ^ (bentDual f₂ ω).val +
              (-1 : ℤ) ^ c₂.val * (-1 : ℤ) ^ (bentDual f₃ ω).val +
              (-1 : ℤ) ^ (c₁ + c₂).val * (-1 : ℤ) ^ (bentDual f₄ ω).val) := by
      ring
    rw [hfac, abs_mul, abs_of_pos hpos, mul_eq_mul_left_iff]
    exact ⟨fun h ↦ h.resolve_right hpos.ne', fun h ↦ Or.inl h⟩
  rw [isBent_iff, and_iff_right heven]
  constructor
  · intro h ω
    rw [← dual_sum_abs_eq_two_iff]
    intro c₁ c₂
    exact (hchar ω c₁ c₂).mp (h (Fin.snoc (Fin.snoc ω c₁) c₂))
  · intro h w
    obtain ⟨ω, c₁, c₂, rfl⟩ := eq_snoc_snoc w
    exact (hchar ω c₁ c₂).mpr ((dual_sum_abs_eq_two_iff _ _ _ _).mpr (h ω) c₁ c₂)

/-- Complementing a bent function complements its Walsh–Hadamard dual:
$(g + 1)^* = g^* + 1$. -/
theorem bentDual_add_one {g : (Fin n → ZMod 2) → ZMod 2} (hg : IsBent g)
    (ω : Fin n → ZMod 2) :
    bentDual (fun x ↦ g x + 1) ω = bentDual g ω + 1 := by
  have hnz : walshTransform g ω ≠ 0 := by
    have habs := hg.2 ω
    have hpos : (0 : ℤ) < (2 : ℤ) ^ (n / 2) := by positivity
    intro h0
    rw [h0, abs_zero] at habs
    omega
  rw [bentDual_def, bentDual_def, walshTransform_add_one]
  split_ifs <;> first | omega | decide

/-- For any bent functions $g, h : \mathbb{F}_2^n \to \mathbb{F}_2$, the concatenation
$g \Vert h \Vert g \Vert (h + 1)$ is automatically bent. -/
theorem isBent_concat4_ghg_succ {g h : (Fin n → ZMod 2) → ZMod 2}
    (hg : IsBent g) (hh : IsBent h) :
    IsBent (concat4 g h g (fun x ↦ h x + 1)) := by
  refine (isBent_concat4_iff_dual_sum hg hh hg (isBent_add_one hh)).mpr fun ω ↦ ?_
  rw [bentDual_add_one hh ω]
  generalize bentDual g ω = a
  generalize bentDual h ω = b
  fin_cases a <;> fin_cases b <;> rfl

end DualBentConcat4

/-! ### $\mathcal{M}^\#$-Membership and Dimension Bounds for $g \Vert h \Vert g \Vert (h+1)$ -/

section DesignGHCriterion

variable {n : ℕ}

private lemma isMSubspace_bot (f : (Fin n → ZMod 2) → ZMod 2) :
    IsMSubspace f (⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) := by
  intro a ha b hb
  rw [Submodule.mem_bot] at ha
  subst ha
  simp

private lemma isMSubspace_ghg_succ_of_case_e
    {g h : (Fin n → ZMod 2) → ZMod 2} {r : ℕ}
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)} {a b : Fin n → ZMod 2}
    (hVg : IsMSubspace g V) (hVh : IsMSubspace h V)
    (hVdim : Module.finrank (ZMod 2) V = r)
    (hderiv : ∀ v ∈ V, ∀ z,
      firstDeriv v g z + firstDeriv v g (z + a) = 0 ∧
      firstDeriv v h z + firstDeriv v (fun x ↦ h x + 1) (z + a) = 0 ∧
      firstDeriv v g z + firstDeriv v h (z + b) = 0 ∧
      firstDeriv v g z + firstDeriv v (fun x ↦ h x + 1) (z + b) = 0)
    (hsum : ∀ x, g x + h (x + b) + g (x + a) + (h (x + a + b) + 1) = 0) :
    ∃ V' : Submodule (ZMod 2) (Fin n → ZMod 2),
      IsMSubspace g V' ∧ IsMSubspace h V' ∧ Module.finrank (ZMod 2) V' = r + 1 := by
  have haV : a ∉ V := by
    intro ha_mem
    have hd := (hderiv a ha_mem 0).2.2.1
    have hs := hsum 0
    simp only [firstDeriv_apply, zero_add] at hd hs
    have hba : b + a = a + b := add_comm b a
    rw [hba] at hd
    generalize g 0 = p at hd hs
    generalize g a = q at hd hs
    generalize h b = s at hd hs
    generalize h (a + b) = t at hd hs
    fin_cases p <;> fin_cases q <;> fin_cases s <;> fin_cases t <;>
      revert hd hs <;> decide
  have ha_g : ∀ v ∈ V, secondDeriv a v g = 0 := fun v hv ↦ by
    ext z
    exact (hderiv v hv z).1
  have ha_h : ∀ v ∈ V, secondDeriv a v h = 0 := fun v hv ↦ by
    ext z
    have hd := (hderiv v hv z).2.1
    rw [firstDeriv_add_const] at hd
    simpa [secondDeriv_apply, firstDeriv_apply, add_assoc] using hd
  have ha0 : a ≠ 0 := fun h0 ↦ haV (h0 ▸ V.zero_mem)
  have hinf : V ⊓ Submodule.span (ZMod 2) {a} = ⊥ := by
    rw [eq_bot_iff]
    intro w ⟨hwV, hwa⟩
    rcases Submodule.mem_span_singleton.mp hwa with ⟨c, rfl⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp
    · rw [one_smul] at hwV
      exact absurd hwV haV
  have hdim_sup : Module.finrank (ZMod 2) ↥(V ⊔ Submodule.span (ZMod 2) {a}) = r + 1 := by
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span (ZMod 2) {a})
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton ha0, hVdim] at hsup
    exact hsup
  exact ⟨V ⊔ Submodule.span (ZMod 2) {a},
    isMSubspace_sup_span_singleton hVg ha_g,
    isMSubspace_sup_span_singleton hVh ha_h, hdim_sup⟩

private lemma exists_common_msubspace_of_isMSubspace_concat4_ghg_succ
    {g h : (Fin n → ZMod 2) → ZMod 2} {r : ℕ}
    {W : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2)}
    (hW : IsMSubspace (concat4 g h g (fun x ↦ h x + 1)) W)
    (hdim : Module.finrank (ZMod 2) W = r + 2) :
    (∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
      IsMSubspace g V ∧ IsMSubspace h V ∧ Module.finrank (ZMod 2) V = r + 2) ∨
    (∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
      IsMSubspace g V ∧ IsMSubspace h V ∧ Module.finrank (ZMod 2) V = r + 1) := by
  rcases (isMSubspace_concat4_iff g h g (fun x ↦ h x + 1) W r hdim).mp hW with
    ⟨V, hVg, hVh, _, _, hVdim, _⟩ |
    ⟨V, _, hVg, hVh, _, _, hVdim, _, _⟩ |
    ⟨V, _, hVg, hVh, _, _, hVdim, _, _⟩ |
    ⟨V, _, hVg, hVh, _, _, hVdim, _, _⟩ |
    ⟨V, a, b, hVg, hVh, _, _, hVdim, hderiv, hsum, _⟩
  · exact Or.inl ⟨V, hVg, hVh, hVdim⟩
  · exact Or.inr ⟨V, hVg, hVh, hVdim⟩
  · exact Or.inr ⟨V, hVg, hVh, hVdim⟩
  · exact Or.inr ⟨V, hVg, hVh, hVdim⟩
  · exact Or.inr (isMSubspace_ghg_succ_of_case_e hVg hVh hVdim hderiv hsum)

/-- For bent functions $g, h : \mathbb{F}_2^n \to \mathbb{F}_2$, the concatenation
$g \Vert h \Vert g \Vert (h + 1)$ belongs to $\mathcal{M}^\#$ if and only if $g$ and $h$ share
an $(n / 2)$-dimensional $\mathcal{M}$-subspace. -/
theorem inCompletedMM_concat4_ghg_succ_iff {g h : (Fin n → ZMod 2) → ZMod 2}
    (hg : IsBent g) (hh : IsBent h) :
    InCompletedMM (concat4 g h g (fun x ↦ h x + 1)) ↔
      ∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
        IsMSubspace g V ∧ IsMSubspace h V ∧ Module.finrank (ZMod 2) V = n / 2 := by
  have hf : IsBent (concat4 g h g (fun x ↦ h x + 1)) := isBent_concat4_ghg_succ hg hh
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · constructor
    · intro _
      exact ⟨⊥, isMSubspace_bot g, isMSubspace_bot h, by simp⟩
    · intro _
      rw [inCompletedMM_iff_exists_isMSubspace hf]
      let v : Fin (0 + 2) → ZMod 2 := ![1, 0]
      have hv0 : v ≠ 0 := fun h0 ↦ one_ne_zero (congrFun h0 0)
      refine ⟨Submodule.span (ZMod 2) {v}, ?_, ?_⟩
      · rw [isMSubspace_span_iff]
        rintro a rfl b rfl
        exact secondDeriv_self _ _
      · rw [finrank_span_singleton hv0]
  · have hn2 : 2 ≤ n := by
      rcases hg.1 with ⟨m, rfl⟩
      omega
    constructor
    · intro hMM
      rw [inCompletedMM_iff_exists_isMSubspace hf] at hMM
      rcases hMM with ⟨W, hW, hWdim⟩
      have hdim : Module.finrank (ZMod 2) W = (n / 2 - 1) + 2 := by omega
      rcases exists_common_msubspace_of_isMSubspace_concat4_ghg_succ hW hdim with
        ⟨V, hVg, _, hVdim⟩ | ⟨V, hVg, hVh, hVdim⟩
      · have hle := finrank_le_half_of_isMSubspace hg hVg
        omega
      · exact ⟨V, hVg, hVh, by omega⟩
    · rintro ⟨V, hVg, hVh, hVdim⟩
      by_contra hnot
      have hcond := (not_inCompletedMM_concat4_iff_of_isBent hn2 hf hg).mp hnot
      apply hcond.1
      refine ⟨V, 0, hVg, hVh, hVg, (isMSubspace_add_const h 1 V).mpr hVh, hVdim,
        Or.inr (Or.inl fun v _ z ↦ ⟨?_, ?_⟩)⟩
      · rw [add_zero, zmod2_add_self]
      · rw [add_zero, firstDeriv_add_const, zmod2_add_self]

/-- For $n \ge 2$ and bent functions $g, h : \mathbb{F}_2^n \to \mathbb{F}_2$, conditions (a)
and (b) of `not_inCompletedMM_concat4_iff` already imply condition (c) and hence
$g \Vert h \Vert g \Vert (h + 1) \notin \mathcal{M}^\#$. -/
theorem concat4_ghg_succ_cond_a_b_implies_outsideMM (hn2 : 2 ≤ n)
    {g h : (Fin n → ZMod 2) → ZMod 2} (hg : IsBent g) (hh : IsBent h)
    (ha : ¬ ∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
      IsMSubspace g V ∧ IsMSubspace h V ∧ IsMSubspace g V ∧
        IsMSubspace (fun x ↦ h x + 1) V ∧ Module.finrank (ZMod 2) V = n / 2 + 1)
    (hb : ¬ ∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : Fin n → ZMod 2),
      IsMSubspace g V ∧ IsMSubspace h V ∧ IsMSubspace g V ∧
        IsMSubspace (fun x ↦ h x + 1) V ∧ Module.finrank (ZMod 2) V = n / 2 ∧
        ((∀ v ∈ V, ∀ z,
            firstDeriv v g z + firstDeriv v h (z + a) = 0 ∧
            firstDeriv v g z + firstDeriv v (fun x ↦ h x + 1) (z + a) = 0) ∨
         (∀ v ∈ V, ∀ z,
            firstDeriv v g z + firstDeriv v g (z + a) = 0 ∧
            firstDeriv v h z + firstDeriv v (fun x ↦ h x + 1) (z + a) = 0) ∨
         (∀ v ∈ V, ∀ z,
            firstDeriv v g z + firstDeriv v (fun x ↦ h x + 1) (z + a) = 0 ∧
            firstDeriv v h z + firstDeriv v g (z + a) = 0))) :
    (¬ ∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a b : Fin n → ZMod 2),
      IsMSubspace g V ∧ IsMSubspace h V ∧ IsMSubspace g V ∧
        IsMSubspace (fun x ↦ h x + 1) V ∧ Module.finrank (ZMod 2) V = n / 2 - 1 ∧
        (∀ v ∈ V, ∀ z,
          firstDeriv v g z + firstDeriv v g (z + a) = 0 ∧
          firstDeriv v h z + firstDeriv v (fun x ↦ h x + 1) (z + a) = 0 ∧
          firstDeriv v g z + firstDeriv v h (z + b) = 0 ∧
          firstDeriv v g z + firstDeriv v (fun x ↦ h x + 1) (z + b) = 0) ∧
        (∀ x, g x + h (x + b) + g (x + a) + (h (x + a + b) + 1) = 0)) ∧
      ¬ InCompletedMM (concat4 g h g (fun x ↦ h x + 1)) := by
  have hc :
      ¬ ∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a b : Fin n → ZMod 2),
        IsMSubspace g V ∧ IsMSubspace h V ∧ IsMSubspace g V ∧
          IsMSubspace (fun x ↦ h x + 1) V ∧ Module.finrank (ZMod 2) V = n / 2 - 1 ∧
          (∀ v ∈ V, ∀ z,
            firstDeriv v g z + firstDeriv v g (z + a) = 0 ∧
            firstDeriv v h z + firstDeriv v (fun x ↦ h x + 1) (z + a) = 0 ∧
            firstDeriv v g z + firstDeriv v h (z + b) = 0 ∧
            firstDeriv v g z + firstDeriv v (fun x ↦ h x + 1) (z + b) = 0) ∧
          (∀ x, g x + h (x + b) + g (x + a) + (h (x + a + b) + 1) = 0) := by
    rintro ⟨V, a, b, hVg, hVh, _, _, hVdim, hderiv, hsum⟩
    obtain ⟨V', hV'g, hV'h, hV'dim⟩ :=
      isMSubspace_ghg_succ_of_case_e hVg hVh hVdim hderiv hsum
    apply hb
    refine ⟨V', 0, hV'g, hV'h, hV'g, (isMSubspace_add_const h 1 V').mpr hV'h,
      by omega, Or.inr (Or.inl fun v _ z ↦ ⟨?_, ?_⟩)⟩
    · rw [add_zero, zmod2_add_self]
    · rw [add_zero, firstDeriv_add_const, zmod2_add_self]
  exact ⟨hc, (not_inCompletedMM_concat4_iff hn2 (isBent_concat4_ghg_succ hg hh)).mpr ⟨ha, hb, hc⟩⟩

/-- If $g : \mathbb{F}_2^n \to \mathbb{F}_2$ is bent and outside $\mathcal{M}^\#$, then for
every bent function $h : \mathbb{F}_2^n \to \mathbb{F}_2$ the concatenation
$g \Vert h \Vert g \Vert (h + 1)$ is bent and outside $\mathcal{M}^\#$ (such functions $g$
occur for $n \ge 8$). -/
theorem not_inCompletedMM_concat4_ghg_succ_of_not_inCompletedMM
    {g h : (Fin n → ZMod 2) → ZMod 2}
    (hg : IsBent g) (hg_out : ¬ InCompletedMM g) (hh : IsBent h) :
    IsBent (concat4 g h g (fun x ↦ h x + 1)) ∧
      ¬ InCompletedMM (concat4 g h g (fun x ↦ h x + 1)) := by
  refine ⟨isBent_concat4_ghg_succ hg hh, fun hMM ↦ ?_⟩
  obtain ⟨V, hVg, _, hVdim⟩ := (inCompletedMM_concat4_ghg_succ_iff hg hh).mp hMM
  exact hg_out ((inCompletedMM_iff_exists_isMSubspace hg).mpr ⟨V, hVg, hVdim⟩)

private lemma exists_subspace_of_finrank_le
    {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [FiniteDimensional (ZMod 2) V]
    (W' : Submodule (ZMod 2) V) {r : ℕ} (hr : r ≤ Module.finrank (ZMod 2) W') :
    ∃ W : Submodule (ZMod 2) V, W ≤ W' ∧ Module.finrank (ZMod 2) W = r := by
  let d := Module.finrank (ZMod 2) W'
  let e : (Fin d → ZMod 2) ≃ₗ[ZMod 2] W' :=
    LinearEquiv.ofFinrankEq (Fin d → ZMod 2) W' (by simp [d])
  let ι : (Fin r → ZMod 2) →ₗ[ZMod 2] (Fin d → ZMod 2) :=
    { toFun := fun v i ↦ if hi : i.val < r then v ⟨i.val, hi⟩ else 0
      map_add' := fun u v ↦ by
        ext i
        by_cases hi : i.val < r <;> simp [hi]
      map_smul' := fun c v ↦ by
        ext i
        by_cases hi : i.val < r <;> simp [hi] }
  have hι_inj : Function.Injective ι := by
    intro u v huv
    ext j
    have h := congrFun huv ⟨j.val, by omega⟩
    simpa [ι, j.isLt] using h
  let φ : (Fin r → ZMod 2) →ₗ[ZMod 2] V := W'.subtype.comp (e.toLinearMap.comp ι)
  have hφ_inj : Function.Injective φ :=
    (Subtype.val_injective).comp (e.injective.comp hι_inj)
  refine ⟨(⊤ : Submodule (ZMod 2) (Fin r → ZMod 2)).map φ, ?_, ?_⟩
  · rintro _ ⟨x, _, rfl⟩
    exact (e (ι x)).2
  · rw [(Submodule.equivMapOfInjective φ hφ_inj ⊤).symm.finrank_eq,
      finrank_top, Module.finrank_fin_fun]

/-- If $g, h : \mathbb{F}_2^n \to \mathbb{F}_2$ are bent functions whose $\mathcal{M}$-subspaces
all have dimension at most $k$ and which share no $k$-dimensional $\mathcal{M}$-subspace, then
$g \Vert h \Vert g \Vert (h + 1)$ is bent and every $\mathcal{M}$-subspace of
$g \Vert h \Vert g \Vert (h + 1)$ has dimension strictly less than $k + 1$. -/
theorem finrank_isMSubspace_concat4_ghg_succ_lt
    {k : ℕ} {g h : (Fin n → ZMod 2) → ZMod 2}
    (hg : IsBent g) (hh : IsBent h)
    (hg_max : ∀ V, IsMSubspace g V → Module.finrank (ZMod 2) V ≤ k)
    (hh_max : ∀ V, IsMSubspace h V → Module.finrank (ZMod 2) V ≤ k)
    (hdisj : ¬ ∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
      IsMSubspace g V ∧ IsMSubspace h V ∧ Module.finrank (ZMod 2) V = k) :
    IsBent (concat4 g h g (fun x ↦ h x + 1)) ∧
      ∀ W : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2),
        IsMSubspace (concat4 g h g (fun x ↦ h x + 1)) W →
          Module.finrank (ZMod 2) W < k + 1 := by
  refine ⟨isBent_concat4_ghg_succ hg hh, fun W' hW' ↦ ?_⟩
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    exact hdisj ⟨⊥, isMSubspace_bot g, isMSubspace_bot h, finrank_bot _ _⟩
  by_contra hlt
  have hle : k + 1 ≤ Module.finrank (ZMod 2) W' := Nat.le_of_not_lt hlt
  obtain ⟨W, hWW', hWdim⟩ := exists_subspace_of_finrank_le W' hle
  have hW : IsMSubspace (concat4 g h g (fun x ↦ h x + 1)) W := isMSubspace_of_le hWW' hW'
  have hdim' : Module.finrank (ZMod 2) W = (k - 1) + 2 := by omega
  rcases exists_common_msubspace_of_isMSubspace_concat4_ghg_succ hW hdim' with
    ⟨V, hVg, hVh, hVdim⟩ | ⟨V, hVg, hVh, hVdim⟩
  · have hsum := Nat.add_le_add (hg_max V hVg) (hh_max V hVh)
    omega
  · exact hdisj ⟨V, hVg, hVh, by omega⟩

end DesignGHCriterion

/-! ### Counterexample to the Affine-Inverse Corollary and Sharp Repair -/

section CounterexampleAndRepair

private def blockDiagC : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  ![![0, 0, 1, 0, 0, 0],
    ![1, 0, 1, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 1, 0, 1],
    ![0, 0, 0, 0, 1, 0]]

private def blockDiagCInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  ![![1, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0],
    ![1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 1, 0, 0]]

private def oneAddBlockDiagCInv : Matrix (Fin 6) (Fin 6) (ZMod 2) :=
  ![![0, 1, 1, 0, 0, 0],
    ![1, 1, 0, 0, 0, 0],
    ![1, 1, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, 1],
    ![0, 0, 0, 1, 1, 0],
    ![0, 0, 0, 1, 1, 1]]

private lemma blockDiagC_mul_inv : blockDiagC * blockDiagCInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma blockDiagCInv_mul : blockDiagCInv * blockDiagC = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma oneAddBlockDiagC_mul_inv : (1 + blockDiagC) * oneAddBlockDiagCInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma oneAddBlockDiagCInv_mul : oneAddBlockDiagCInv * (1 + blockDiagC) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

private lemma isUnit_det_and_bijective_of_inv {m : ℕ} (M N : Matrix (Fin m) (Fin m) (ZMod 2))
    (hMN : M * N = 1) (hNM : N * M = 1) :
    IsUnit M.det ∧ Function.Bijective M.mulVec := by
  refine ⟨?_, ?_⟩
  · have hdet : M.det * N.det = 1 := by
      rw [← Matrix.det_mul, hMN, Matrix.det_one]
    exact isUnit_iff_exists_inv.mpr ⟨N.det, hdet⟩
  · refine Function.bijective_iff_has_inverse.mpr ⟨N.mulVec, ?_, ?_⟩
    · intro x
      rw [Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec]
    · intro x
      rw [Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec]

/-- Explicit $6$-variable counterexample to the claim that for a bent Maiorana–McFarland
function $q(x, y) = x \cdot \pi(y)$ with a unique $(n / 2)$-dimensional $\mathcal{M}$-subspace
and invertible matrices $A$ and $I + A$, the concatenation
$q \Vert (q \circ A) \Vert q \Vert (q \circ A + 1)$ must lie outside $\mathcal{M}^\#$.
Taking $A = \mathrm{diag}(C, C)$ with $C$ the companion matrix of $t^3 + t + 1$ over
$\mathbb{F}_2$, both $A$ and $I + A$ are invertible, yet $A$ fixes the unique $3$-dimensional
$\mathcal{M}$-subspace of $q$, so $q \Vert (q \circ A) \Vert q \Vert (q \circ A + 1)$ belongs to
$\mathcal{M}^\#$. -/
theorem cor_r_ind_counterexample :
    ∃ (π : Equiv.Perm (Fin 3 → ZMod 2)) (A : Matrix (Fin 6) (Fin 6) (ZMod 2)),
      let q : (Fin (2 * 3) → ZMod 2) → ZMod 2 :=
        fun w ↦ dotProduct
          (fun i ↦ w ((Fin.castAdd 3 i).cast (by ring : 2 * 3 = 3 + 3).symm))
          (π (fun j ↦ w ((Fin.natAdd 3 j).cast (by ring : 2 * 3 = 3 + 3).symm)))
      let h : (Fin (2 * 3) → ZMod 2) → ZMod 2 := fun x ↦ q (A.mulVec x)
      IsBent q ∧
        (∃! V : Submodule (ZMod 2) (Fin (2 * 3) → ZMod 2),
          IsMSubspace q V ∧ Module.finrank (ZMod 2) V = 3) ∧
        IsUnit A.det ∧ IsUnit (1 + A).det ∧
        Function.Bijective A.mulVec ∧ Function.Bijective (1 + A).mulVec ∧
        IsBent (concat4 q h q (fun x ↦ h x + 1)) ∧
        InCompletedMM (concat4 q h q (fun x ↦ h x + 1)) := by
  obtain ⟨π, hq_bent, hq_uniq⟩ := exists_perm_mm_unique_isMSubspace (m := 3) (by decide)
  have h33 : 2 * 3 = 3 + 3 := by ring
  let q : (Fin (2 * 3) → ZMod 2) → ZMod 2 :=
    fun w ↦ dotProduct
      (fun i ↦ w ((Fin.castAdd 3 i).cast h33.symm))
      (π (fun j ↦ w ((Fin.natAdd 3 j).cast h33.symm)))
  let V₀ : Submodule (ZMod 2) (Fin (2 * 3) → ZMod 2) :=
    { carrier := {w | ∀ j : Fin 3, w ((Fin.natAdd 3 j).cast h33.symm) = 0}
      zero_mem' := fun _ ↦ rfl
      add_mem' := fun {u₁ u₂} hu₁ hu₂ j ↦ by
        change u₁ _ + u₂ _ = 0
        rw [hu₁ j, hu₂ j, add_zero]
      smul_mem' := fun c {u} hu j ↦ by
        change c * u _ = 0
        rw [hu j, mul_zero] }
  have hV₀_sub : IsMSubspace q V₀ := by
    intro a ha b hb
    ext w
    simp only [secondDeriv_apply, Pi.zero_apply]
    have hq_val : ∀ u : Fin (2 * 3) → ZMod 2,
        q u = dotProduct (fun i ↦ u ((Fin.castAdd 3 i).cast h33.symm))
          (π (fun j ↦ u ((Fin.natAdd 3 j).cast h33.symm))) := fun _ ↦ rfl
    have hra : (fun j : Fin 3 ↦ (w + a) ((Fin.natAdd 3 j).cast h33.symm)) =
        fun j : Fin 3 ↦ w ((Fin.natAdd 3 j).cast h33.symm) := by
      ext j
      rw [Pi.add_apply, ha j, add_zero]
    have hrb : (fun j : Fin 3 ↦ (w + b) ((Fin.natAdd 3 j).cast h33.symm)) =
        fun j : Fin 3 ↦ w ((Fin.natAdd 3 j).cast h33.symm) := by
      ext j
      rw [Pi.add_apply, hb j, add_zero]
    have hrab : (fun j : Fin 3 ↦ (w + a + b) ((Fin.natAdd 3 j).cast h33.symm)) =
        fun j : Fin 3 ↦ w ((Fin.natAdd 3 j).cast h33.symm) := by
      ext j
      rw [Pi.add_apply, Pi.add_apply, ha j, hb j, add_zero, add_zero]
    rw [hq_val w, hq_val (w + b), hq_val (w + a), hq_val (w + a + b), hra, hrb, hrab]
    have hadd_b : (fun i : Fin 3 ↦ (w + b) ((Fin.castAdd 3 i).cast h33.symm)) =
        (fun i ↦ w ((Fin.castAdd 3 i).cast h33.symm)) +
        (fun i ↦ b ((Fin.castAdd 3 i).cast h33.symm)) := rfl
    have hadd_a : (fun i : Fin 3 ↦ (w + a) ((Fin.castAdd 3 i).cast h33.symm)) =
        (fun i ↦ w ((Fin.castAdd 3 i).cast h33.symm)) +
        (fun i ↦ a ((Fin.castAdd 3 i).cast h33.symm)) := rfl
    have hadd_ab : (fun i : Fin 3 ↦ (w + a + b) ((Fin.castAdd 3 i).cast h33.symm)) =
        (fun i ↦ w ((Fin.castAdd 3 i).cast h33.symm)) +
        (fun i ↦ a ((Fin.castAdd 3 i).cast h33.symm)) +
        (fun i ↦ b ((Fin.castAdd 3 i).cast h33.symm)) := rfl
    rw [hadd_b, hadd_a, hadd_ab, add_dotProduct, add_dotProduct, add_dotProduct, add_dotProduct]
    generalize dotProduct (fun i ↦ w ((Fin.castAdd 3 i).cast h33.symm))
      (π (fun j ↦ w ((Fin.natAdd 3 j).cast h33.symm))) = pw
    generalize dotProduct (fun i ↦ a ((Fin.castAdd 3 i).cast h33.symm))
      (π (fun j ↦ w ((Fin.natAdd 3 j).cast h33.symm))) = pa
    generalize dotProduct (fun i ↦ b ((Fin.castAdd 3 i).cast h33.symm))
      (π (fun j ↦ w ((Fin.natAdd 3 j).cast h33.symm))) = pb
    fin_cases pw <;> fin_cases pa <;> fin_cases pb <;> decide
  have hV₀_dim : Module.finrank (ZMod 2) V₀ = 3 := by
    let eV0 : (Fin 3 → ZMod 2) ≃ₗ[ZMod 2] V₀ :=
      { toFun := fun x ↦ ⟨fun k ↦ if hk : k.val < 3 then x ⟨k.val, hk⟩ else 0, fun j ↦ by
          simp⟩
        map_add' := fun x₁ x₂ ↦ Subtype.ext (funext fun k ↦ by
          by_cases hk : k.val < 3 <;> simp [hk])
        map_smul' := fun c x ↦ Subtype.ext (funext fun k ↦ by
          by_cases hk : k.val < 3 <;> simp [hk])
        invFun := fun v i ↦ v.1 ⟨i.val, by omega⟩
        left_inv := fun x ↦ funext fun i ↦ by simp [i.isLt]
        right_inv := fun v ↦ Subtype.ext (funext fun k ↦ by
          by_cases hk : k.val < 3
          · simp [hk]
          · simp only [hk, ↓reduceDIte]
            let j : Fin 3 := ⟨k.val - 3, by omega⟩
            have hk_eq : k = (Fin.natAdd 3 j).cast h33.symm := by
              ext
              simp [j]
              omega
            rw [hk_eq, v.2 j]) }
    rw [← eV0.finrank_eq, Module.finrank_fin_fun]
  obtain ⟨hA_det, hA_bij⟩ :=
    isUnit_det_and_bijective_of_inv blockDiagC blockDiagCInv blockDiagC_mul_inv blockDiagCInv_mul
  obtain ⟨hIA_det, hIA_bij⟩ :=
    isUnit_det_and_bijective_of_inv (1 + blockDiagC) oneAddBlockDiagCInv
      oneAddBlockDiagC_mul_inv oneAddBlockDiagCInv_mul
  let A_equiv : (Fin (2 * 3) → ZMod 2) ≃ₗ[ZMod 2] (Fin (2 * 3) → ZMod 2) :=
    { toFun := blockDiagC.mulVec
      map_add' := Matrix.mulVec_add blockDiagC
      map_smul' := fun c x ↦ Matrix.mulVec_smul blockDiagC c x
      invFun := blockDiagCInv.mulVec
      left_inv := fun x ↦ by
        change (blockDiagCInv.mulVec (blockDiagC.mulVec x)) = x
        rw [Matrix.mulVec_mulVec, blockDiagCInv_mul, Matrix.one_mulVec]
      right_inv := fun x ↦ by
        change (blockDiagC.mulVec (blockDiagCInv.mulVec x)) = x
        rw [Matrix.mulVec_mulVec, blockDiagC_mul_inv, Matrix.one_mulVec] }
  let h : (Fin (2 * 3) → ZMod 2) → ZMod 2 := fun x ↦ q (blockDiagC.mulVec x)
  have hh_bent : IsBent h :=
    isBent_of_isEAEquiv hq_bent
      ⟨A_equiv.toAffineEquiv, AffineMap.const (ZMod 2) _ 0, fun x ↦ by
        simp only [AffineMap.const_apply, add_zero]; rfl⟩
  have hV₀_map_le : V₀.map A_equiv.toLinearMap ≤ V₀ := by
    rintro _ ⟨w, hw, rfl⟩ j
    have hw3 : w 3 = 0 := hw 0
    have hw4 : w 4 = 0 := hw 1
    have hw5 : w 5 = 0 := hw 2
    fin_cases j <;>
      simp [A_equiv, blockDiagC, Matrix.mulVec, dotProduct, Fin.sum_univ_six, hw3, hw4, hw5]
  have hV₀_map_eq : V₀.map A_equiv.toLinearMap = V₀ :=
    Submodule.eq_of_le_of_finrank_eq hV₀_map_le (LinearEquiv.finrank_map_eq A_equiv V₀)
  have hV₀_h : IsMSubspace h V₀ := by
    change IsMSubspace (fun x ↦ q (A_equiv x)) V₀
    rw [isMSubspace_comp_linearEquiv q A_equiv V₀, hV₀_map_eq]
    exact hV₀_sub
  refine ⟨π, blockDiagC, hq_bent, hq_uniq, hA_det, hIA_det, hA_bij, hIA_bij,
    isBent_concat4_ghg_succ hq_bent hh_bent, ?_⟩
  exact (inCompletedMM_concat4_ghg_succ_iff hq_bent hh_bent).mpr
    ⟨V₀, hV₀_sub, hV₀_h, hV₀_dim⟩

/-- Sharp necessary and sufficient criterion replacing the flawed affine-inverse corollary: if
$g : \mathbb{F}_2^n \to \mathbb{F}_2$ is bent with a unique $(n / 2)$-dimensional
$\mathcal{M}$-subspace $V$, and $A$ is a linear automorphism of $\mathbb{F}_2^n$ with
$h = g \circ A$, then $g \Vert h \Vert g \Vert (h + 1) \notin \mathcal{M}^\#$ if and only if
$A(V) \neq V$. -/
theorem not_inCompletedMM_concat4_ghg_succ_of_unique_msubspace_map_ne
    {n : ℕ} {g : (Fin n → ZMod 2) → ZMod 2} (hg : IsBent g)
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hV_sub : IsMSubspace g V) (hV_dim : Module.finrank (ZMod 2) V = n / 2)
    (hV_uniq : ∀ U : Submodule (ZMod 2) (Fin n → ZMod 2),
      IsMSubspace g U → Module.finrank (ZMod 2) U = n / 2 → U = V)
    (A : (Fin n → ZMod 2) ≃ₗ[ZMod 2] (Fin n → ZMod 2)) :
    let h : (Fin n → ZMod 2) → ZMod 2 := fun x ↦ g (A x)
    ¬ InCompletedMM (concat4 g h g (fun x ↦ h x + 1)) ↔ V.map A.toLinearMap ≠ V := by
  let h : (Fin n → ZMod 2) → ZMod 2 := fun x ↦ g (A x)
  have hh : IsBent h :=
    isBent_of_isEAEquiv hg
      ⟨A.toAffineEquiv, AffineMap.const (ZMod 2) _ 0, fun x ↦ by simp [h]⟩
  dsimp only
  rw [inCompletedMM_concat4_ghg_succ_iff hg hh, not_iff_not]
  constructor
  · rintro ⟨U, hUg, hUh, hUdim⟩
    have hUV : U = V := hV_uniq U hUg hUdim
    subst hUV
    have hmap_sub : IsMSubspace g (U.map A.toLinearMap) :=
      (isMSubspace_comp_linearEquiv g A U).mp hUh
    have hmap_dim : Module.finrank (ZMod 2) (U.map A.toLinearMap) = n / 2 := by
      rw [LinearEquiv.finrank_map_eq A U, hUdim]
    exact hV_uniq (U.map A.toLinearMap) hmap_sub hmap_dim
  · intro hmap
    refine ⟨V, hV_sub, ?_, hV_dim⟩
    rw [isMSubspace_comp_linearEquiv g A V, hmap]
    exact hV_sub

end CounterexampleAndRepair

end Papers.arxiv_2404_16220
