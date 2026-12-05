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

public import Papers.arxiv_2404_16220.Dillon

import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Structure of $\mathcal{M}$-Subspaces for Four-Function Concatenations

This module develops the second-order derivative formulas and $\mathcal{M}$-subspace
classification for the four-function Boolean concatenation $f = f_1 \Vert f_2 \Vert f_3 \Vert f_4$
on $\mathbb{F}_2^{n+2}$.

## Main declarations

- `embed00`, `embed00_apply`, `embed00_injective`: the canonical linear embedding
  $v \mapsto (v, 0, 0)$ from $\mathbb{F}_2^n$ into $\mathbb{F}_2^{n+2}$.
- `secondDeriv_concat4_00_00`, `secondDeriv_concat4_10_00`, `secondDeriv_concat4_01_00`,
  `secondDeriv_concat4_11_00`, `secondDeriv_concat4_01_10`: explicit second-order derivative
  formulas for $f_1 \Vert f_2 \Vert f_3 \Vert f_4$.
- `isMSubspace_concat4_iff`: classification of all $(k+2)$-dimensional $\mathcal{M}$-subspaces
  of $f_1 \Vert f_2 \Vert f_3 \Vert f_4$ into five canonical forms according to the image of the
  projection onto the last two coordinates.
- `not_inCompletedMM_concat4_iff`: characterization of when a bent four-function concatenation lies
  outside $\mathcal{M}^\#$.
- `cor_4concatenation_cond_a_of_isBent`, `not_inCompletedMM_concat4_iff_of_isBent`: automatic
  satisfaction of the first condition when the component functions are bent.

## Source correspondence

Section on concatenation of four functions of
Kudin–Pasalic–Polujan–Zhang (`arXiv:2404.16220v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_16220

section EmbeddingAndDerivatives

variable {n : ℕ}

/-- Linear embedding $\mathbb{F}_2^n \hookrightarrow \mathbb{F}_2^{n+2}$ appending two zero
coordinates, $v \mapsto (v, 0, 0)$. -/
def embed00 : (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin (n + 2) → ZMod 2) where
  toFun v := Fin.snoc (Fin.snoc v 0) 0
  map_add' u v := by simp
  map_smul' c v := by
    ext i
    rcases Fin.eq_castSucc_or_eq_last i with ⟨j, rfl⟩ | rfl
    · rcases Fin.eq_castSucc_or_eq_last j with ⟨k, rfl⟩ | rfl <;> simp
    · simp

/-- Definitional unfolding of `embed00`. -/
lemma embed00_def :
    (embed00 (n := n) : (Fin n → ZMod 2) → (Fin (n + 2) → ZMod 2)) =
      fun v : Fin n → ZMod 2 ↦ Fin.snoc (Fin.snoc v 0) 0 := by
  rfl

/-- Pointwise evaluation of `embed00`. -/
@[simp, grind =]
lemma embed00_apply (v : Fin n → ZMod 2) :
    embed00 v = Fin.snoc (Fin.snoc v 0) 0 := by
  rfl

lemma embed00_injective : Function.Injective (embed00 (n := n)) := by
  intro u v huv
  ext i
  have h := congrFun huv i.castSucc.castSucc
  simpa [embed00_apply, Fin.snoc_castSucc] using h

lemma snoc_snoc_zero_zero_mem_map_embed00_iff
    {V : Submodule (ZMod 2) (Fin n → ZMod 2)} {v : Fin n → ZMod 2} :
    Fin.snoc (Fin.snoc v 0) 0 ∈ V.map (embed00 (n := n)) ↔ v ∈ V := by
  simp only [Submodule.mem_map, embed00_apply]
  exact ⟨fun ⟨u, hu, huv⟩ ↦ (embed00_injective huv) ▸ hu, fun hv ↦ ⟨v, hv, rfl⟩⟩

@[simp]
lemma finrank_map_embed00 (V : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    Module.finrank (ZMod 2) (V.map (embed00 (n := n))) = Module.finrank (ZMod 2) V :=
  (Submodule.equivMapOfInjective embed00 embed00_injective V).symm.finrank_eq

private lemma eq_snoc_snoc (w : Fin (n + 2) → ZMod 2) :
    ∃ (z : Fin n → ZMod 2) (b₁ b₂ : ZMod 2), Fin.snoc (Fin.snoc z b₁) b₂ = w := by
  refine ⟨Fin.init (Fin.init w), (Fin.init w) (Fin.last n), w (Fin.last (n + 1)), ?_⟩
  rw [Fin.snoc_init_self, Fin.snoc_init_self]

private lemma vec_add_cancel_right (x a : Fin n → ZMod 2) : x + a + a = x := by
  rw [add_assoc, vec_add_self, add_zero]

private lemma vec_add_left_comm_cancel (x a b : Fin n → ZMod 2) : x + a + b + a = x + b := by
  rw [add_assoc x a b, add_comm a b, ← add_assoc, vec_add_cancel_right]

private lemma concat4_eq_zero_iff (g₁ g₂ g₃ g₄ : (Fin n → ZMod 2) → ZMod 2) :
    concat4 g₁ g₂ g₃ g₄ = 0 ↔ g₁ = 0 ∧ g₂ = 0 ∧ g₃ = 0 ∧ g₄ = 0 := by
  constructor
  · intro h
    refine ⟨funext fun z ↦ ?_, funext fun z ↦ ?_, funext fun z ↦ ?_, funext fun z ↦ ?_⟩
    · simpa using congrFun h (Fin.snoc (Fin.snoc z 0) 0)
    · simpa using congrFun h (Fin.snoc (Fin.snoc z 1) 0)
    · simpa using congrFun h (Fin.snoc (Fin.snoc z 0) 1)
    · simpa using congrFun h (Fin.snoc (Fin.snoc z 1) 1)
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    ext w
    obtain ⟨z, b₁, b₂, rfl⟩ := eq_snoc_snoc w
    simp [concat4_snoc_snoc]

private lemma secondDeriv_concat4_snoc_eq (f g : (Fin (n + 2) → ZMod 2) → ZMod 2)
    (h00 : ∀ z : Fin n → ZMod 2,
      f (Fin.snoc (Fin.snoc z 0) 0) = g (Fin.snoc (Fin.snoc z 0) 0))
    (h01 : ∀ z : Fin n → ZMod 2,
      f (Fin.snoc (Fin.snoc z 0) 1) = g (Fin.snoc (Fin.snoc z 0) 1))
    (h10 : ∀ z : Fin n → ZMod 2,
      f (Fin.snoc (Fin.snoc z 1) 0) = g (Fin.snoc (Fin.snoc z 1) 0))
    (h11 : ∀ z : Fin n → ZMod 2,
      f (Fin.snoc (Fin.snoc z 1) 1) = g (Fin.snoc (Fin.snoc z 1) 1)) :
    f = g := by
  ext w
  obtain ⟨z, c₁, c₂, rfl⟩ := eq_snoc_snoc w
  rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c₂ with rfl | rfl
  · exact h00 z
  · exact h01 z
  · exact h10 z
  · exact h11 z

/-- Second-order derivative of `concat4 f₁ f₂ f₃ f₄` along $(a, 0, 0)$ and $(b, 0, 0)$. -/
theorem secondDeriv_concat4_00_00 (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (a b : Fin n → ZMod 2) :
    secondDeriv (Fin.snoc (Fin.snoc a 0) 0) (Fin.snoc (Fin.snoc b 0) 0)
        (concat4 f₁ f₂ f₃ f₄) =
      concat4 (secondDeriv a b f₁) (secondDeriv a b f₂)
        (secondDeriv a b f₃) (secondDeriv a b f₄) := by
  refine secondDeriv_concat4_snoc_eq _ _ ?_ ?_ ?_ ?_ <;> intro z <;>
    simp [secondDeriv_apply, snoc_add_snoc]

/-- Second-order derivative of `concat4 f₁ f₂ f₃ f₄` along $(a, 1, 0)$ and $(b, 0, 0)$. -/
theorem secondDeriv_concat4_10_00 (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (a b : Fin n → ZMod 2) :
    let g₁ : (Fin n → ZMod 2) → ZMod 2 :=
      fun z ↦ firstDeriv b f₁ z + firstDeriv b f₂ (z + a)
    let g₃ : (Fin n → ZMod 2) → ZMod 2 :=
      fun z ↦ firstDeriv b f₃ z + firstDeriv b f₄ (z + a)
    secondDeriv (Fin.snoc (Fin.snoc a 1) 0) (Fin.snoc (Fin.snoc b 0) 0)
        (concat4 f₁ f₂ f₃ f₄) =
      concat4 g₁ (fun z ↦ g₁ (z + a)) g₃ (fun z ↦ g₃ (z + a)) := by
  intro g₁ g₃
  refine secondDeriv_concat4_snoc_eq _ _ ?_ ?_ ?_ ?_ <;> intro z <;>
    · dsimp only [g₁, g₃]
      simp [secondDeriv_apply, snoc_add_snoc, vec_add_cancel_right]
      abel

/-- Second-order derivative of `concat4 f₁ f₂ f₃ f₄` along $(a, 0, 1)$ and $(b, 0, 0)$. -/
theorem secondDeriv_concat4_01_00 (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (a b : Fin n → ZMod 2) :
    let g₁ : (Fin n → ZMod 2) → ZMod 2 :=
      fun z ↦ firstDeriv b f₁ z + firstDeriv b f₃ (z + a)
    let g₂ : (Fin n → ZMod 2) → ZMod 2 :=
      fun z ↦ firstDeriv b f₂ z + firstDeriv b f₄ (z + a)
    secondDeriv (Fin.snoc (Fin.snoc a 0) 1) (Fin.snoc (Fin.snoc b 0) 0)
        (concat4 f₁ f₂ f₃ f₄) =
      concat4 g₁ g₂ (fun z ↦ g₁ (z + a)) (fun z ↦ g₂ (z + a)) := by
  intro g₁ g₂
  refine secondDeriv_concat4_snoc_eq _ _ ?_ ?_ ?_ ?_ <;> intro z <;>
    · dsimp only [g₁, g₂]
      simp [secondDeriv_apply, snoc_add_snoc, vec_add_cancel_right]
      abel

/-- Second-order derivative of `concat4 f₁ f₂ f₃ f₄` along $(a, 1, 1)$ and $(b, 0, 0)$. -/
theorem secondDeriv_concat4_11_00 (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (a b : Fin n → ZMod 2) :
    let g₁ : (Fin n → ZMod 2) → ZMod 2 :=
      fun z ↦ firstDeriv b f₁ z + firstDeriv b f₄ (z + a)
    let g₂ : (Fin n → ZMod 2) → ZMod 2 :=
      fun z ↦ firstDeriv b f₂ z + firstDeriv b f₃ (z + a)
    secondDeriv (Fin.snoc (Fin.snoc a 1) 1) (Fin.snoc (Fin.snoc b 0) 0)
        (concat4 f₁ f₂ f₃ f₄) =
      concat4 g₁ g₂ (fun z ↦ g₂ (z + a)) (fun z ↦ g₁ (z + a)) := by
  intro g₁ g₂
  refine secondDeriv_concat4_snoc_eq _ _ ?_ ?_ ?_ ?_ <;> intro z <;>
    · dsimp only [g₁, g₂]
      simp [secondDeriv_apply, snoc_add_snoc, vec_add_cancel_right]
      abel

/-- Second-order derivative of `concat4 f₁ f₂ f₃ f₄` along $(a, 0, 1)$ and $(b, 1, 0)$. -/
theorem secondDeriv_concat4_01_10 (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (a b : Fin n → ZMod 2) :
    let h : (Fin n → ZMod 2) → ZMod 2 :=
      fun z ↦ f₁ z + f₂ (z + b) + f₃ (z + a) + f₄ (z + a + b)
    secondDeriv (Fin.snoc (Fin.snoc a 0) 1) (Fin.snoc (Fin.snoc b 1) 0)
        (concat4 f₁ f₂ f₃ f₄) =
      concat4 h (fun z ↦ h (z + b)) (fun z ↦ h (z + a)) (fun z ↦ h (z + a + b)) := by
  intro h
  ext w
  obtain ⟨z, c₁, c₂, rfl⟩ := eq_snoc_snoc w
  simp only [secondDeriv_apply, snoc_add_snoc, add_zero]
  rcases zmod2_eq_zero_or_one c₁ with rfl | rfl <;>
    rcases zmod2_eq_zero_or_one c₂ with rfl | rfl
  · simp [h]
  · dsimp only [h]
    simp [vec_add_cancel_right]
    abel
  · dsimp only [h]
    simp [vec_add_cancel_right, vec_add_left_comm_cancel, add_right_comm z b a]
    abel
  · dsimp only [h]
    simp [vec_add_cancel_right, vec_add_left_comm_cancel]
    abel

end EmbeddingAndDerivatives

section MSubspaceClassification

variable {n : ℕ}

private lemma secondDeriv_concat4_00_00_eq_zero_iff
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) (a b : Fin n → ZMod 2) :
    secondDeriv (Fin.snoc (Fin.snoc a 0) 0) (Fin.snoc (Fin.snoc b 0) 0)
        (concat4 f₁ f₂ f₃ f₄) = 0 ↔
      secondDeriv a b f₁ = 0 ∧ secondDeriv a b f₂ = 0 ∧
        secondDeriv a b f₃ = 0 ∧ secondDeriv a b f₄ = 0 := by
  rw [secondDeriv_concat4_00_00, concat4_eq_zero_iff]

private lemma secondDeriv_concat4_10_00_eq_zero_iff
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) (a b : Fin n → ZMod 2) :
    secondDeriv (Fin.snoc (Fin.snoc a 1) 0) (Fin.snoc (Fin.snoc b 0) 0)
        (concat4 f₁ f₂ f₃ f₄) = 0 ↔
      ∀ z, firstDeriv b f₁ z + firstDeriv b f₂ (z + a) = 0 ∧
        firstDeriv b f₃ z + firstDeriv b f₄ (z + a) = 0 := by
  rw [secondDeriv_concat4_10_00, concat4_eq_zero_iff]
  constructor
  · rintro ⟨h1, _, h3, _⟩ z
    exact ⟨congrFun h1 z, congrFun h3 z⟩
  · intro h
    refine ⟨funext fun z ↦ (h z).1, funext fun z ↦ (h (z + a)).1,
      funext fun z ↦ (h z).2, funext fun z ↦ (h (z + a)).2⟩

private lemma secondDeriv_concat4_01_00_eq_zero_iff
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) (a b : Fin n → ZMod 2) :
    secondDeriv (Fin.snoc (Fin.snoc a 0) 1) (Fin.snoc (Fin.snoc b 0) 0)
        (concat4 f₁ f₂ f₃ f₄) = 0 ↔
      ∀ z, firstDeriv b f₁ z + firstDeriv b f₃ (z + a) = 0 ∧
        firstDeriv b f₂ z + firstDeriv b f₄ (z + a) = 0 := by
  rw [secondDeriv_concat4_01_00, concat4_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2, _, _⟩ z
    exact ⟨congrFun h1 z, congrFun h2 z⟩
  · intro h
    refine ⟨funext fun z ↦ (h z).1, funext fun z ↦ (h z).2,
      funext fun z ↦ (h (z + a)).1, funext fun z ↦ (h (z + a)).2⟩

private lemma secondDeriv_concat4_11_00_eq_zero_iff
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) (a b : Fin n → ZMod 2) :
    secondDeriv (Fin.snoc (Fin.snoc a 1) 1) (Fin.snoc (Fin.snoc b 0) 0)
        (concat4 f₁ f₂ f₃ f₄) = 0 ↔
      ∀ z, firstDeriv b f₁ z + firstDeriv b f₄ (z + a) = 0 ∧
        firstDeriv b f₂ z + firstDeriv b f₃ (z + a) = 0 := by
  rw [secondDeriv_concat4_11_00, concat4_eq_zero_iff]
  constructor
  · rintro ⟨h1, h2, _, _⟩ z
    exact ⟨congrFun h1 z, congrFun h2 z⟩
  · intro h
    refine ⟨funext fun z ↦ (h z).1, funext fun z ↦ (h z).2,
      funext fun z ↦ (h (z + a)).2, funext fun z ↦ (h (z + a)).1⟩

private lemma secondDeriv_concat4_01_10_eq_zero_iff
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) (a b : Fin n → ZMod 2) :
    secondDeriv (Fin.snoc (Fin.snoc a 0) 1) (Fin.snoc (Fin.snoc b 1) 0)
        (concat4 f₁ f₂ f₃ f₄) = 0 ↔
      ∀ x, f₁ x + f₂ (x + b) + f₃ (x + a) + f₄ (x + a + b) = 0 := by
  rw [secondDeriv_concat4_01_10, concat4_eq_zero_iff]
  constructor
  · rintro ⟨h, _, _, _⟩ x
    exact congrFun h x
  · intro h
    refine ⟨funext h, funext fun z ↦ h (z + b), funext fun z ↦ h (z + a),
      funext fun z ↦ h (z + a + b)⟩

private def proj2 (n : ℕ) : (Fin (n + 2) → ZMod 2) →ₗ[ZMod 2] (Fin 2 → ZMod 2) where
  toFun w i := w (Fin.natAdd n i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma proj2_snoc_snoc (z : Fin n → ZMod 2) (b₁ b₂ : ZMod 2) :
    proj2 n (Fin.snoc (Fin.snoc z b₁) b₂) = ![b₁, b₂] := by
  let w : Fin (n + 2) → ZMod 2 := Fin.snoc (Fin.snoc z b₁) b₂
  ext i
  fin_cases i
  · change w (Fin.natAdd n 0) = b₁
    rw [show Fin.natAdd n (0 : Fin 2) = Fin.castSucc (Fin.last n) by ext; simp]
    simp [w, Fin.snoc_castSucc]
  · change w (Fin.natAdd n 1) = b₂
    rw [show Fin.natAdd n (1 : Fin 2) = Fin.last (n + 1) by ext; simp]
    simp [w]

private lemma proj2_embed00 (v : Fin n → ZMod 2) : proj2 n (embed00 v) = 0 := by
  rw [embed00_apply, proj2_snoc_snoc]
  ext i; fin_cases i <;> rfl

private lemma proj2_eq_zero_iff_mem_range_embed00 (w : Fin (n + 2) → ZMod 2) :
    proj2 n w = 0 ↔ ∃ v : Fin n → ZMod 2, embed00 v = w := by
  obtain ⟨z, b₁, b₂, rfl⟩ := eq_snoc_snoc w
  constructor
  · intro h
    rw [proj2_snoc_snoc] at h
    have hb₁ : b₁ = 0 := congrFun h 0
    have hb₂ : b₂ = 0 := congrFun h 1
    subst hb₁ hb₂
    exact ⟨z, rfl⟩
  · rintro ⟨v, hv⟩
    rw [← hv]
    exact proj2_embed00 v

private lemma fin2_cases (u : Fin 2 → ZMod 2) :
    u = 0 ∨ u = ![(1 : ZMod 2), 0] ∨ u = ![0, (1 : ZMod 2)] ∨ u = ![(1 : ZMod 2), 1] := by
  rcases zmod2_eq_zero_or_one (u 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (u 1) with h1 | h1
  · left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; left; ext i; fin_cases i <;> simp [h0, h1]
  · right; right; right; ext i; fin_cases i <;> simp [h0, h1]

private lemma mem_span_singleton_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {x v : V} : x ∈ Submodule.span (ZMod 2) {v} ↔ x = 0 ∨ x = v := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rcases zmod2_eq_zero_or_one c with rfl | rfl <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0, zero_smul _ _⟩
    · exact ⟨1, one_smul _ _⟩

private lemma submodule_fin2_cases (R : Submodule (ZMod 2) (Fin 2 → ZMod 2)) :
    R = ⊥ ∨
    R = Submodule.span (ZMod 2) {![(1 : ZMod 2), 0]} ∨
    R = Submodule.span (ZMod 2) {![0, (1 : ZMod 2)]} ∨
    R = Submodule.span (ZMod 2) {![(1 : ZMod 2), 1]} ∨
    R = ⊤ := by
  have h10_01 : (![(1 : ZMod 2), 0] + ![0, 1] : Fin 2 → ZMod 2) = ![1, 1] := by
    ext i; fin_cases i <;> decide
  have h10_11 : (![(1 : ZMod 2), 0] + ![1, 1] : Fin 2 → ZMod 2) = ![0, 1] := by
    ext i; fin_cases i <;> decide
  have h01_11 : (![(0 : ZMod 2), 1] + ![1, 1] : Fin 2 → ZMod 2) = ![1, 0] := by
    ext i; fin_cases i <;> decide
  by_cases h10 : ![(1 : ZMod 2), 0] ∈ R
  · by_cases h01 : ![0, (1 : ZMod 2)] ∈ R
    · right; right; right; right
      rw [eq_top_iff]
      intro u _
      rcases fin2_cases u with rfl | rfl | rfl | rfl
      · exact R.zero_mem
      · exact h10
      · exact h01
      · rw [← h10_01]; exact R.add_mem h10 h01
    · right; left
      ext u
      rw [mem_span_singleton_zmod2]
      constructor
      · intro hu
        rcases fin2_cases u with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hu h01
        · exact absurd (h10_11 ▸ R.add_mem h10 hu) h01
      · rintro (rfl | rfl)
        · exact R.zero_mem
        · exact h10
  · by_cases h01 : ![0, (1 : ZMod 2)] ∈ R
    · right; right; left
      ext u
      rw [mem_span_singleton_zmod2]
      constructor
      · intro hu
        rcases fin2_cases u with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hu h10
        · exact Or.inr rfl
        · exact absurd (h01_11 ▸ R.add_mem h01 hu) h10
      · rintro (rfl | rfl)
        · exact R.zero_mem
        · exact h01
    · by_cases h11 : ![(1 : ZMod 2), 1] ∈ R
      · right; right; right; left
        ext u
        rw [mem_span_singleton_zmod2]
        constructor
        · intro hu
          rcases fin2_cases u with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact absurd hu h10
          · exact absurd hu h01
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact R.zero_mem
          · exact h11
      · left
        ext u
        rw [Submodule.mem_bot]
        constructor
        · intro hu
          rcases fin2_cases u with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd hu h10
          · exact absurd hu h01
          · exact absurd hu h11
        · rintro rfl; exact R.zero_mem

private lemma finrank_map_embed00_sup_span_singleton
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : Fin n → ZMod 2)
    {b₁ b₂ : ZMod 2} (hb : b₁ ≠ 0 ∨ b₂ ≠ 0) :
    Module.finrank (ZMod 2)
        ↥(V.map (embed00 (n := n)) ⊔
          Submodule.span (ZMod 2) ({Fin.snoc (Fin.snoc a b₁) b₂} : Set (Fin (n + 2) → ZMod 2))) =
      Module.finrank (ZMod 2) V + 1 := by
  let u : Fin (n + 2) → ZMod 2 := Fin.snoc (Fin.snoc a b₁) b₂
  have hpu : proj2 n u ≠ 0 := by
    rw [proj2_snoc_snoc]
    intro h0
    rcases hb with hb₁ | hb₂
    · exact hb₁ (congrFun h0 0)
    · exact hb₂ (congrFun h0 1)
  have hu0 : u ≠ 0 := fun h ↦ hpu (by simp [h])
  have hinf : V.map (embed00 (n := n)) ⊓ Submodule.span (ZMod 2) {u} = ⊥ := by
    rw [eq_bot_iff]
    intro w ⟨hwV, hwu⟩
    rcases mem_span_singleton_zmod2.mp hwu with rfl | rfl
    · simp
    · rcases Submodule.mem_map.mp hwV with ⟨v, _, hv⟩
      have h0 : proj2 n u = 0 := (proj2_eq_zero_iff_mem_range_embed00 u).mpr ⟨v, hv⟩
      exact absurd h0 hpu
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (V.map (embed00 (n := n))) (Submodule.span (ZMod 2) {u})
  rw [hinf, finrank_bot, add_zero, finrank_map_embed00, finrank_span_singleton hu0] at hsum
  exact hsum

private lemma finrank_map_embed00_sup_span_pair
    (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a b : Fin n → ZMod 2) :
    Module.finrank (ZMod 2)
        ↥(V.map (embed00 (n := n)) ⊔ Submodule.span (ZMod 2)
          ({Fin.snoc (Fin.snoc a 0) 1, Fin.snoc (Fin.snoc b 1) 0} :
            Set (Fin (n + 2) → ZMod 2))) =
      Module.finrank (ZMod 2) V + 2 := by
  let u₁ : Fin (n + 2) → ZMod 2 := Fin.snoc (Fin.snoc a 0) 1
  let u₂ : Fin (n + 2) → ZMod 2 := Fin.snoc (Fin.snoc b 1) 0
  have hp₁ : proj2 n u₁ = ![0, 1] := proj2_snoc_snoc a 0 1
  have hp₂ : proj2 n u₂ = ![1, 0] := proj2_snoc_snoc b 1 0
  have hp₁₂ : proj2 n (u₁ + u₂) = ![1, 1] := by
    rw [map_add, hp₁, hp₂]
    ext i; fin_cases i <;> decide
  have hu₂0 : u₂ ≠ 0 := fun h ↦ by
    have := congrArg (fun x ↦ proj2 n x 0) h
    rw [hp₂, map_zero] at this
    exact one_ne_zero this
  have hli : LinearIndependent (ZMod 2) ![u₁, u₂] := by
    rw [linearIndependent_fin2]
    refine ⟨hu₂0, fun c hc ↦ ?_⟩
    change c • u₂ = u₁ at hc
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · rw [zero_smul] at hc
      have := congrArg (fun x ↦ proj2 n x 1) hc
      rw [map_zero, hp₁] at this
      exact zero_ne_one this
    · rw [one_smul] at hc
      have := congrArg (fun x ↦ proj2 n x 0) hc
      rw [hp₁, hp₂] at this
      exact one_ne_zero this
  have hspan_eq : Submodule.span (ZMod 2) {u₁, u₂} =
      Submodule.span (ZMod 2) (Set.range ![u₁, u₂]) := by
    congr 1
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    tauto
  have hdim_span : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {u₁, u₂}) = 2 := by
    rw [hspan_eq, finrank_span_eq_card hli, Fintype.card_fin]
  have hspan_sup : Submodule.span (ZMod 2) {u₁, u₂} =
      Submodule.span (ZMod 2) {u₁} ⊔ Submodule.span (ZMod 2) {u₂} := by
    rw [Submodule.span_insert, sup_comm]
  have hinf : V.map (embed00 (n := n)) ⊓ Submodule.span (ZMod 2) {u₁, u₂} = ⊥ := by
    rw [eq_bot_iff]
    intro w ⟨hwV, hwu⟩
    rw [hspan_sup, SetLike.mem_coe, Submodule.mem_sup] at hwu
    rcases hwu with ⟨x₁, hx₁, x₂, hx₂, rfl⟩
    rcases Submodule.mem_map.mp hwV with ⟨v, _, hv⟩
    have hp0 : proj2 n (x₁ + x₂) = 0 :=
      (proj2_eq_zero_iff_mem_range_embed00 (x₁ + x₂)).mpr ⟨v, hv⟩
    rcases mem_span_singleton_zmod2.mp hx₁ with rfl | rfl <;>
      rcases mem_span_singleton_zmod2.mp hx₂ with rfl | rfl
    · simp
    · exfalso; have := congrFun hp0 0; rw [zero_add, hp₂] at this; exact one_ne_zero this
    · exfalso; have := congrFun hp0 1; rw [add_zero, hp₁] at this; exact one_ne_zero this
    · exfalso; have := congrFun hp0 0; rw [hp₁₂] at this; exact one_ne_zero this
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq
    (V.map (embed00 (n := n))) (Submodule.span (ZMod 2) {u₁, u₂})
  rw [hinf, finrank_bot, add_zero, finrank_map_embed00, hdim_span] at hsum
  exact hsum

private lemma eq_map_embed00_sup_span_singleton
    (W : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2))
    (a : Fin n → ZMod 2) (b₁ b₂ : ZMod 2)
    (haW : Fin.snoc (Fin.snoc a b₁) b₂ ∈ W)
    (hmem : ∀ w ∈ W, proj2 n w = 0 ∨ proj2 n w = ![b₁, b₂]) :
    W = (W.comap (embed00 (n := n))).map (embed00 (n := n)) ⊔
      Submodule.span (ZMod 2) {Fin.snoc (Fin.snoc a b₁) b₂} := by
  refine le_antisymm (fun w hw ↦ ?_)
    (sup_le (Submodule.map_le_iff_le_comap.mpr le_rfl)
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr haW)))
  rcases hmem w hw with h0 | h1
  · obtain ⟨v, rfl⟩ := (proj2_eq_zero_iff_mem_range_embed00 w).mp h0
    exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hw)
  · have hpadd : proj2 n (w + Fin.snoc (Fin.snoc a b₁) b₂) = 0 := by
      change proj2 n w + proj2 n (Fin.snoc (Fin.snoc a b₁) b₂) = 0
      rw [h1, proj2_snoc_snoc]
      ext i; fin_cases i <;> simp
    obtain ⟨v, hv⟩ := (proj2_eq_zero_iff_mem_range_embed00 _).mp hpadd
    have hvV : v ∈ W.comap (embed00 (n := n)) := by
      change embed00 v ∈ W; rw [hv]; exact W.add_mem hw haW
    have hw_eq : w = embed00 v + Fin.snoc (Fin.snoc a b₁) b₂ := by
      rw [hv, add_assoc, vec_add_self, add_zero]
    rw [hw_eq]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_map_of_mem hvV))
      (Submodule.mem_sup_right (Submodule.subset_span rfl))

private lemma isMSubspace_concat4_of_forms
    {f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2}
    {W : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2)}
    (hforms :
      (∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
          W = V.map embed00) ∨
      (∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
          (∀ v ∈ V, ∀ z,
            firstDeriv v f₁ z + firstDeriv v f₂ (z + a) = 0 ∧
            firstDeriv v f₃ z + firstDeriv v f₄ (z + a) = 0) ∧
          W = V.map embed00 ⊔ Submodule.span (ZMod 2) {Fin.snoc (Fin.snoc a 1) 0}) ∨
      (∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
          (∀ v ∈ V, ∀ z,
            firstDeriv v f₁ z + firstDeriv v f₃ (z + a) = 0 ∧
            firstDeriv v f₂ z + firstDeriv v f₄ (z + a) = 0) ∧
          W = V.map embed00 ⊔ Submodule.span (ZMod 2) {Fin.snoc (Fin.snoc a 0) 1}) ∨
      (∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
          (∀ v ∈ V, ∀ z,
            firstDeriv v f₁ z + firstDeriv v f₄ (z + a) = 0 ∧
            firstDeriv v f₂ z + firstDeriv v f₃ (z + a) = 0) ∧
          W = V.map embed00 ⊔ Submodule.span (ZMod 2) {Fin.snoc (Fin.snoc a 1) 1}) ∨
      (∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a b : Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
          (∀ v ∈ V, ∀ z,
            firstDeriv v f₁ z + firstDeriv v f₃ (z + a) = 0 ∧
            firstDeriv v f₂ z + firstDeriv v f₄ (z + a) = 0 ∧
            firstDeriv v f₁ z + firstDeriv v f₂ (z + b) = 0 ∧
            firstDeriv v f₃ z + firstDeriv v f₄ (z + b) = 0) ∧
          (∀ x, f₁ x + f₂ (x + b) + f₃ (x + a) + f₄ (x + a + b) = 0) ∧
          W = V.map embed00 ⊔
            Submodule.span (ZMod 2)
              {Fin.snoc (Fin.snoc a 0) 1, Fin.snoc (Fin.snoc b 1) 0})) :
    IsMSubspace (concat4 f₁ f₂ f₃ f₄) W := by
  have hbase : ∀ (V : Submodule (ZMod 2) (Fin n → ZMod 2)),
      IsMSubspace f₁ V → IsMSubspace f₂ V → IsMSubspace f₃ V → IsMSubspace f₄ V →
      IsMSubspace (concat4 f₁ f₂ f₃ f₄) (V.map (embed00 (n := n))) := by
    intro V h1 h2 h3 h4 w₁ hw₁ w₂ hw₂
    rcases Submodule.mem_map.mp hw₁ with ⟨v₁, hv₁, rfl⟩
    rcases Submodule.mem_map.mp hw₂ with ⟨v₂, hv₂, rfl⟩
    exact (secondDeriv_concat4_00_00_eq_zero_iff f₁ f₂ f₃ f₄ v₁ v₂).mpr
      ⟨h1 v₁ hv₁ v₂ hv₂, h2 v₁ hv₁ v₂ hv₂, h3 v₁ hv₁ v₂ hv₂, h4 v₁ hv₁ v₂ hv₂⟩
  rcases hforms with
    ⟨V, h1, h2, h3, h4, rfl⟩ |
    ⟨V, a, h1, h2, h3, h4, hderiv, rfl⟩ |
    ⟨V, a, h1, h2, h3, h4, hderiv, rfl⟩ |
    ⟨V, a, h1, h2, h3, h4, hderiv, rfl⟩ |
    ⟨V, a, b, h1, h2, h3, h4, hderiv, hsum, rfl⟩
  · exact hbase V h1 h2 h3 h4
  · refine isMSubspace_sup_span_singleton (hbase V h1 h2 h3 h4) fun w hw ↦ ?_
    rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
    exact (secondDeriv_concat4_10_00_eq_zero_iff f₁ f₂ f₃ f₄ a v).mpr (hderiv v hv)
  · refine isMSubspace_sup_span_singleton (hbase V h1 h2 h3 h4) fun w hw ↦ ?_
    rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
    exact (secondDeriv_concat4_01_00_eq_zero_iff f₁ f₂ f₃ f₄ a v).mpr (hderiv v hv)
  · refine isMSubspace_sup_span_singleton (hbase V h1 h2 h3 h4) fun w hw ↦ ?_
    rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
    exact (secondDeriv_concat4_11_00_eq_zero_iff f₁ f₂ f₃ f₄ a v).mpr (hderiv v hv)
  · have hU₁ : IsMSubspace (concat4 f₁ f₂ f₃ f₄)
        (V.map embed00 ⊔ Submodule.span (ZMod 2) {Fin.snoc (Fin.snoc a 0) 1}) := by
      refine isMSubspace_sup_span_singleton (hbase V h1 h2 h3 h4) fun w hw ↦ ?_
      rcases Submodule.mem_map.mp hw with ⟨v, hv, rfl⟩
      exact (secondDeriv_concat4_01_00_eq_zero_iff f₁ f₂ f₃ f₄ a v).mpr
        fun z ↦ ⟨(hderiv v hv z).1, (hderiv v hv z).2.1⟩
    have hsup_eq : V.map (embed00 (n := n)) ⊔
          Submodule.span (ZMod 2) {Fin.snoc (Fin.snoc a 0) 1, Fin.snoc (Fin.snoc b 1) 0} =
        (V.map (embed00 (n := n)) ⊔ Submodule.span (ZMod 2) {Fin.snoc (Fin.snoc a 0) 1}) ⊔
          Submodule.span (ZMod 2) {Fin.snoc (Fin.snoc b 1) 0} := by
      rw [Submodule.span_insert, ← sup_assoc]
    rw [hsup_eq]
    refine isMSubspace_sup_span_singleton hU₁ fun w hw ↦ ?_
    rw [Submodule.mem_sup] at hw
    rcases hw with ⟨w₁, hw₁, w₂, hw₂, rfl⟩
    have hw₁_eq : secondDeriv (Fin.snoc (Fin.snoc b 1) 0) w₁ (concat4 f₁ f₂ f₃ f₄) = 0 := by
      rcases Submodule.mem_map.mp hw₁ with ⟨v, hv, rfl⟩
      exact (secondDeriv_concat4_10_00_eq_zero_iff f₁ f₂ f₃ f₄ b v).mpr
        fun z ↦ ⟨(hderiv v hv z).2.2.1, (hderiv v hv z).2.2.2⟩
    have hw₂_eq : secondDeriv (Fin.snoc (Fin.snoc b 1) 0) w₂ (concat4 f₁ f₂ f₃ f₄) = 0 := by
      rcases mem_span_singleton_zmod2.mp hw₂ with rfl | rfl
      · simp
      · rw [secondDeriv_comm]
        exact (secondDeriv_concat4_01_10_eq_zero_iff f₁ f₂ f₃ f₄ a b).mpr hsum
    exact secondDeriv_add_right_of_eq_zero hw₁_eq hw₂_eq

/-- Classification of $(k + 2)$-dimensional $\mathcal{M}$-subspaces of the four-function
concatenation $f_1 \Vert f_2 \Vert f_3 \Vert f_4$. -/
theorem isMSubspace_concat4_iff
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2)
    (W : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2))
    (k : ℕ) (hdim : Module.finrank (ZMod 2) W = k + 2) :
    IsMSubspace (concat4 f₁ f₂ f₃ f₄) W ↔
      (∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
          Module.finrank (ZMod 2) V = k + 2 ∧ W = V.map embed00) ∨
      (∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
          Module.finrank (ZMod 2) V = k + 1 ∧
          (∀ v ∈ V, ∀ z,
            firstDeriv v f₁ z + firstDeriv v f₂ (z + a) = 0 ∧
            firstDeriv v f₃ z + firstDeriv v f₄ (z + a) = 0) ∧
          W = V.map embed00 ⊔ Submodule.span (ZMod 2) {Fin.snoc (Fin.snoc a 1) 0}) ∨
      (∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
          Module.finrank (ZMod 2) V = k + 1 ∧
          (∀ v ∈ V, ∀ z,
            firstDeriv v f₁ z + firstDeriv v f₃ (z + a) = 0 ∧
            firstDeriv v f₂ z + firstDeriv v f₄ (z + a) = 0) ∧
          W = V.map embed00 ⊔ Submodule.span (ZMod 2) {Fin.snoc (Fin.snoc a 0) 1}) ∨
      (∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
          Module.finrank (ZMod 2) V = k + 1 ∧
          (∀ v ∈ V, ∀ z,
            firstDeriv v f₁ z + firstDeriv v f₄ (z + a) = 0 ∧
            firstDeriv v f₂ z + firstDeriv v f₃ (z + a) = 0) ∧
          W = V.map embed00 ⊔ Submodule.span (ZMod 2) {Fin.snoc (Fin.snoc a 1) 1}) ∨
      (∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a b : Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
          Module.finrank (ZMod 2) V = k ∧
          (∀ v ∈ V, ∀ z,
            firstDeriv v f₁ z + firstDeriv v f₃ (z + a) = 0 ∧
            firstDeriv v f₂ z + firstDeriv v f₄ (z + a) = 0 ∧
            firstDeriv v f₁ z + firstDeriv v f₂ (z + b) = 0 ∧
            firstDeriv v f₃ z + firstDeriv v f₄ (z + b) = 0) ∧
          (∀ x, f₁ x + f₂ (x + b) + f₃ (x + a) + f₄ (x + a + b) = 0) ∧
          W = V.map embed00 ⊔
            Submodule.span (ZMod 2)
              {Fin.snoc (Fin.snoc a 0) 1, Fin.snoc (Fin.snoc b 1) 0}) := by
  constructor
  · intro hW
    let P : W →ₗ[ZMod 2] (Fin 2 → ZMod 2) := (proj2 n).domRestrict W
    let V : Submodule (ZMod 2) (Fin n → ZMod 2) := W.comap (embed00 (n := n))
    have hV_map_le : V.map (embed00 (n := n)) ≤ W :=
      Submodule.map_le_iff_le_comap.mpr le_rfl
    have hV_eq_ker : V.map (embed00 (n := n)) = (LinearMap.ker P).map W.subtype := by
      ext w
      simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.coe_subtype]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨⟨embed00 v, hv⟩, proj2_embed00 v, rfl⟩
      · rintro ⟨⟨w', hw'⟩, hP, rfl⟩
        obtain ⟨v, rfl⟩ := (proj2_eq_zero_iff_mem_range_embed00 w').mp hP
        exact ⟨v, hw', rfl⟩
    have hV_dim_ker : Module.finrank (ZMod 2) V = Module.finrank (ZMod 2) (LinearMap.ker P) := by
      rw [← finrank_map_embed00 V, hV_eq_ker, Submodule.finrank_map_subtype_eq]
    have hrank := LinearMap.finrank_range_add_finrank_ker P
    rw [hdim, ← hV_dim_ker] at hrank
    have hall : ∀ u ∈ V, ∀ v ∈ V,
        secondDeriv u v f₁ = 0 ∧ secondDeriv u v f₂ = 0 ∧
          secondDeriv u v f₃ = 0 ∧ secondDeriv u v f₄ = 0 := fun u hu v hv ↦
      (secondDeriv_concat4_00_00_eq_zero_iff f₁ f₂ f₃ f₄ u v).mp
        (hW (embed00 u) hu (embed00 v) hv)
    have hV_sub : IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V :=
      ⟨fun u hu v hv ↦ (hall u hu v hv).1, fun u hu v hv ↦ (hall u hu v hv).2.1,
        fun u hu v hv ↦ (hall u hu v hv).2.2.1, fun u hu v hv ↦ (hall u hu v hv).2.2.2⟩
    have hlift : ∀ b₁ b₂ : ZMod 2, ![b₁, b₂] ∈ LinearMap.range P →
        ∃ a : Fin n → ZMod 2, Fin.snoc (Fin.snoc a b₁) b₂ ∈ W := by
      rintro b₁ b₂ ⟨⟨w, hw⟩, hPw⟩
      obtain ⟨a, c₁, c₂, rfl⟩ := eq_snoc_snoc w
      have hPw' : proj2 n (Fin.snoc (Fin.snoc a c₁) c₂) = ![b₁, b₂] := hPw
      rw [proj2_snoc_snoc] at hPw'
      have hc₁ : c₁ = b₁ := congrFun hPw' 0
      have hc₂ : c₂ = b₂ := congrFun hPw' 1
      subst hc₁ hc₂
      exact ⟨a, hw⟩
    rcases submodule_fin2_cases (LinearMap.range P) with hR | hR | hR | hR | hR
    · left
      have hdimV : Module.finrank (ZMod 2) V = k + 2 := by
        rw [hR, finrank_bot, zero_add] at hrank
        exact hrank
      refine ⟨V, hV_sub.1, hV_sub.2.1, hV_sub.2.2.1, hV_sub.2.2.2, hdimV,
        le_antisymm (fun w hw ↦ ?_) hV_map_le⟩
      have hPw : P ⟨w, hw⟩ ∈ LinearMap.range P := ⟨⟨w, hw⟩, rfl⟩
      rw [hR, Submodule.mem_bot] at hPw
      obtain ⟨v, rfl⟩ := (proj2_eq_zero_iff_mem_range_embed00 w).mp hPw
      exact Submodule.mem_map_of_mem hw
    · right; left
      have hdimR : Module.finrank (ZMod 2) (LinearMap.range P) = 1 := by
        rw [hR]; exact finrank_span_singleton (fun h0 ↦ one_ne_zero (congrFun h0 0))
      have hdimV : Module.finrank (ZMod 2) V = k + 1 := by omega
      obtain ⟨a, haW⟩ := hlift 1 0 (hR ▸ Submodule.subset_span rfl)
      refine ⟨V, a, hV_sub.1, hV_sub.2.1, hV_sub.2.2.1, hV_sub.2.2.2, hdimV,
        fun v hv ↦ (secondDeriv_concat4_10_00_eq_zero_iff f₁ f₂ f₃ f₄ a v).mp (hW _ haW _ hv),
        eq_map_embed00_sup_span_singleton W a 1 0 haW fun w hw ↦ ?_⟩
      have hPw : P ⟨w, hw⟩ ∈ LinearMap.range P := ⟨⟨w, hw⟩, rfl⟩
      rwa [hR, mem_span_singleton_zmod2] at hPw
    · right; right; left
      have hdimR : Module.finrank (ZMod 2) (LinearMap.range P) = 1 := by
        rw [hR]; exact finrank_span_singleton (fun h0 ↦ one_ne_zero (congrFun h0 1))
      have hdimV : Module.finrank (ZMod 2) V = k + 1 := by omega
      obtain ⟨a, haW⟩ := hlift 0 1 (hR ▸ Submodule.subset_span rfl)
      refine ⟨V, a, hV_sub.1, hV_sub.2.1, hV_sub.2.2.1, hV_sub.2.2.2, hdimV,
        fun v hv ↦ (secondDeriv_concat4_01_00_eq_zero_iff f₁ f₂ f₃ f₄ a v).mp (hW _ haW _ hv),
        eq_map_embed00_sup_span_singleton W a 0 1 haW fun w hw ↦ ?_⟩
      have hPw : P ⟨w, hw⟩ ∈ LinearMap.range P := ⟨⟨w, hw⟩, rfl⟩
      rwa [hR, mem_span_singleton_zmod2] at hPw
    · right; right; right; left
      have hdimR : Module.finrank (ZMod 2) (LinearMap.range P) = 1 := by
        rw [hR]; exact finrank_span_singleton (fun h0 ↦ one_ne_zero (congrFun h0 0))
      have hdimV : Module.finrank (ZMod 2) V = k + 1 := by omega
      obtain ⟨a, haW⟩ := hlift 1 1 (hR ▸ Submodule.subset_span rfl)
      refine ⟨V, a, hV_sub.1, hV_sub.2.1, hV_sub.2.2.1, hV_sub.2.2.2, hdimV,
        fun v hv ↦ (secondDeriv_concat4_11_00_eq_zero_iff f₁ f₂ f₃ f₄ a v).mp (hW _ haW _ hv),
        eq_map_embed00_sup_span_singleton W a 1 1 haW fun w hw ↦ ?_⟩
      have hPw : P ⟨w, hw⟩ ∈ LinearMap.range P := ⟨⟨w, hw⟩, rfl⟩
      rwa [hR, mem_span_singleton_zmod2] at hPw
    · right; right; right; right
      have hdimR : Module.finrank (ZMod 2) (LinearMap.range P) = 2 := by
        rw [hR, finrank_top, Module.finrank_fin_fun]
      have hdimV : Module.finrank (ZMod 2) V = k := by omega
      obtain ⟨a, haW⟩ := hlift 0 1 (by rw [hR]; trivial)
      obtain ⟨b, hbW⟩ := hlift 1 0 (by rw [hR]; trivial)
      have hderiv : ∀ v ∈ V, ∀ z,
          firstDeriv v f₁ z + firstDeriv v f₃ (z + a) = 0 ∧
          firstDeriv v f₂ z + firstDeriv v f₄ (z + a) = 0 ∧
          firstDeriv v f₁ z + firstDeriv v f₂ (z + b) = 0 ∧
          firstDeriv v f₃ z + firstDeriv v f₄ (z + b) = 0 := fun v hv z ↦ by
        have h01 := (secondDeriv_concat4_01_00_eq_zero_iff f₁ f₂ f₃ f₄ a v).mp
          (hW _ haW _ hv) z
        have h10 := (secondDeriv_concat4_10_00_eq_zero_iff f₁ f₂ f₃ f₄ b v).mp
          (hW _ hbW _ hv) z
        exact ⟨h01.1, h01.2, h10.1, h10.2⟩
      have hsum : ∀ x, f₁ x + f₂ (x + b) + f₃ (x + a) + f₄ (x + a + b) = 0 :=
        (secondDeriv_concat4_01_10_eq_zero_iff f₁ f₂ f₃ f₄ a b).mp (hW _ haW _ hbW)
      refine ⟨V, a, b, hV_sub.1, hV_sub.2.1, hV_sub.2.2.1, hV_sub.2.2.2, hdimV, hderiv, hsum,
        le_antisymm (fun w hw ↦ ?_) (sup_le hV_map_le (Submodule.span_le.mpr ?_))⟩
      · rcases fin2_cases (proj2 n w) with hp | hp | hp | hp
        · obtain ⟨v, rfl⟩ := (proj2_eq_zero_iff_mem_range_embed00 w).mp hp
          exact Submodule.mem_sup_left (Submodule.mem_map_of_mem hw)
        · have hpadd : proj2 n (w + Fin.snoc (Fin.snoc b 1) 0) = 0 := by
            rw [map_add, hp, proj2_snoc_snoc]; ext i; fin_cases i <;> decide
          obtain ⟨v, hv⟩ := (proj2_eq_zero_iff_mem_range_embed00 _).mp hpadd
          have hvV : v ∈ V := by change embed00 v ∈ W; rw [hv]; exact W.add_mem hw hbW
          have hw_eq : w = embed00 v + Fin.snoc (Fin.snoc b 1) 0 := by
            rw [hv, add_assoc, vec_add_self, add_zero]
          rw [hw_eq]
          exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_map_of_mem hvV))
            (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
        · have hpadd : proj2 n (w + Fin.snoc (Fin.snoc a 0) 1) = 0 := by
            rw [map_add, hp, proj2_snoc_snoc]; ext i; fin_cases i <;> decide
          obtain ⟨v, hv⟩ := (proj2_eq_zero_iff_mem_range_embed00 _).mp hpadd
          have hvV : v ∈ V := by change embed00 v ∈ W; rw [hv]; exact W.add_mem hw haW
          have hw_eq : w = embed00 v + Fin.snoc (Fin.snoc a 0) 1 := by
            rw [hv, add_assoc, vec_add_self, add_zero]
          rw [hw_eq]
          exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_map_of_mem hvV))
            (Submodule.mem_sup_right (Submodule.subset_span (by simp)))
        · have hpadd :
              proj2 n (w + (Fin.snoc (Fin.snoc a 0) 1 + Fin.snoc (Fin.snoc b 1) 0)) = 0 := by
            rw [map_add, map_add, hp, proj2_snoc_snoc, proj2_snoc_snoc]
            ext i; fin_cases i <;> decide
          obtain ⟨v, hv⟩ := (proj2_eq_zero_iff_mem_range_embed00 _).mp hpadd
          have hvV : v ∈ V := by
            change embed00 v ∈ W; rw [hv]; exact W.add_mem hw (W.add_mem haW hbW)
          have hw_eq :
              w = embed00 v + (Fin.snoc (Fin.snoc a 0) 1 + Fin.snoc (Fin.snoc b 1) 0) := by
            rw [hv, add_assoc, vec_add_self, add_zero]
          rw [hw_eq]
          exact Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.mem_map_of_mem hvV))
            (Submodule.mem_sup_right (Submodule.add_mem _
              (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))))
      · rintro x (rfl | rfl) <;> assumption
  · intro h
    apply isMSubspace_concat4_of_forms
    rcases h with
      ⟨V, h1, h2, h3, h4, _, hW⟩ |
      ⟨V, a, h1, h2, h3, h4, _, hderiv, hW⟩ |
      ⟨V, a, h1, h2, h3, h4, _, hderiv, hW⟩ |
      ⟨V, a, h1, h2, h3, h4, _, hderiv, hW⟩ |
      ⟨V, a, b, h1, h2, h3, h4, _, hderiv, hsum, hW⟩
    · exact Or.inl ⟨V, h1, h2, h3, h4, hW⟩
    · exact Or.inr (Or.inl ⟨V, a, h1, h2, h3, h4, hderiv, hW⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨V, a, h1, h2, h3, h4, hderiv, hW⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨V, a, h1, h2, h3, h4, hderiv, hW⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨V, a, b, h1, h2, h3, h4, hderiv, hsum, hW⟩)))

/-- Characterization of when a bent four-function concatenation $f_1 \Vert f_2 \Vert f_3 \Vert f_4$
lies outside the completed Maiorana–McFarland class $\mathcal{M}^\#$. -/
theorem not_inCompletedMM_concat4_iff (hn2 : 2 ≤ n)
    {f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsBent (concat4 f₁ f₂ f₃ f₄)) :
    ¬ InCompletedMM (concat4 f₁ f₂ f₃ f₄) ↔
      (¬ ∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
          Module.finrank (ZMod 2) V = n / 2 + 1) ∧
      (¬ ∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
          Module.finrank (ZMod 2) V = n / 2 ∧
          ((∀ v ∈ V, ∀ z,
              firstDeriv v f₁ z + firstDeriv v f₂ (z + a) = 0 ∧
              firstDeriv v f₃ z + firstDeriv v f₄ (z + a) = 0) ∨
           (∀ v ∈ V, ∀ z,
              firstDeriv v f₁ z + firstDeriv v f₃ (z + a) = 0 ∧
              firstDeriv v f₂ z + firstDeriv v f₄ (z + a) = 0) ∨
           (∀ v ∈ V, ∀ z,
              firstDeriv v f₁ z + firstDeriv v f₄ (z + a) = 0 ∧
              firstDeriv v f₂ z + firstDeriv v f₃ (z + a) = 0))) ∧
      (¬ ∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a b : Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
          Module.finrank (ZMod 2) V = n / 2 - 1 ∧
          (∀ v ∈ V, ∀ z,
            firstDeriv v f₁ z + firstDeriv v f₃ (z + a) = 0 ∧
            firstDeriv v f₂ z + firstDeriv v f₄ (z + a) = 0 ∧
            firstDeriv v f₁ z + firstDeriv v f₂ (z + b) = 0 ∧
            firstDeriv v f₃ z + firstDeriv v f₄ (z + b) = 0) ∧
          (∀ x, f₁ x + f₂ (x + b) + f₃ (x + a) + f₄ (x + a + b) = 0)) := by
  have hk2 : n / 2 - 1 + 2 = (n + 2) / 2 := by omega
  have hk1 : n / 2 - 1 + 1 = n / 2 := by omega
  have hpos :
      (∃ W : Submodule (ZMod 2) (Fin (n + 2) → ZMod 2),
        IsMSubspace (concat4 f₁ f₂ f₃ f₄) W ∧ Module.finrank (ZMod 2) W = (n + 2) / 2) ↔
      (∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
          Module.finrank (ZMod 2) V = n / 2 + 1) ∨
      (∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
          Module.finrank (ZMod 2) V = n / 2 ∧
          ((∀ v ∈ V, ∀ z,
              firstDeriv v f₁ z + firstDeriv v f₂ (z + a) = 0 ∧
              firstDeriv v f₃ z + firstDeriv v f₄ (z + a) = 0) ∨
           (∀ v ∈ V, ∀ z,
              firstDeriv v f₁ z + firstDeriv v f₃ (z + a) = 0 ∧
              firstDeriv v f₂ z + firstDeriv v f₄ (z + a) = 0) ∨
           (∀ v ∈ V, ∀ z,
              firstDeriv v f₁ z + firstDeriv v f₄ (z + a) = 0 ∧
              firstDeriv v f₂ z + firstDeriv v f₃ (z + a) = 0))) ∨
      (∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a b : Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
          Module.finrank (ZMod 2) V = n / 2 - 1 ∧
          (∀ v ∈ V, ∀ z,
            firstDeriv v f₁ z + firstDeriv v f₃ (z + a) = 0 ∧
            firstDeriv v f₂ z + firstDeriv v f₄ (z + a) = 0 ∧
            firstDeriv v f₁ z + firstDeriv v f₂ (z + b) = 0 ∧
            firstDeriv v f₃ z + firstDeriv v f₄ (z + b) = 0) ∧
          (∀ x, f₁ x + f₂ (x + b) + f₃ (x + a) + f₄ (x + a + b) = 0)) := by
    constructor
    · rintro ⟨W, hW, hdim⟩
      have hdim' : Module.finrank (ZMod 2) W = (n / 2 - 1) + 2 := hdim.trans hk2.symm
      rcases (isMSubspace_concat4_iff f₁ f₂ f₃ f₄ W (n / 2 - 1) hdim').mp hW with
        ⟨V, h1, h2, h3, h4, hV, _⟩ |
        ⟨V, a, h1, h2, h3, h4, hV, hderiv, _⟩ |
        ⟨V, a, h1, h2, h3, h4, hV, hderiv, _⟩ |
        ⟨V, a, h1, h2, h3, h4, hV, hderiv, _⟩ |
        ⟨V, a, b, h1, h2, h3, h4, hV, hderiv, hsum, _⟩
      · exact Or.inl ⟨V, h1, h2, h3, h4, by omega⟩
      · exact Or.inr (Or.inl ⟨V, a, h1, h2, h3, h4, by omega, Or.inl hderiv⟩)
      · exact Or.inr (Or.inl ⟨V, a, h1, h2, h3, h4, by omega, Or.inr (Or.inl hderiv)⟩)
      · exact Or.inr (Or.inl ⟨V, a, h1, h2, h3, h4, by omega, Or.inr (Or.inr hderiv)⟩)
      · exact Or.inr (Or.inr ⟨V, a, b, h1, h2, h3, h4, hV, hderiv, hsum⟩)
    · rintro (⟨V, h1, h2, h3, h4, hV⟩ |
        ⟨V, a, h1, h2, h3, h4, hV, hderiv | hderiv | hderiv⟩ |
        ⟨V, a, b, h1, h2, h3, h4, hV, hderiv, hsum⟩)
      · refine ⟨V.map embed00, ?_, by rw [finrank_map_embed00]; omega⟩
        exact isMSubspace_concat4_of_forms (Or.inl ⟨V, h1, h2, h3, h4, rfl⟩)
      · refine ⟨V.map embed00 ⊔ Submodule.span (ZMod 2) {Fin.snoc (Fin.snoc a 1) 0}, ?_, ?_⟩
        · exact isMSubspace_concat4_of_forms
            (Or.inr (Or.inl ⟨V, a, h1, h2, h3, h4, hderiv, rfl⟩))
        · rw [finrank_map_embed00_sup_span_singleton V a (Or.inl one_ne_zero)]; omega
      · refine ⟨V.map embed00 ⊔ Submodule.span (ZMod 2) {Fin.snoc (Fin.snoc a 0) 1}, ?_, ?_⟩
        · exact isMSubspace_concat4_of_forms
            (Or.inr (Or.inr (Or.inl ⟨V, a, h1, h2, h3, h4, hderiv, rfl⟩)))
        · rw [finrank_map_embed00_sup_span_singleton V a (Or.inr one_ne_zero)]; omega
      · refine ⟨V.map embed00 ⊔ Submodule.span (ZMod 2) {Fin.snoc (Fin.snoc a 1) 1}, ?_, ?_⟩
        · exact isMSubspace_concat4_of_forms
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨V, a, h1, h2, h3, h4, hderiv, rfl⟩))))
        · rw [finrank_map_embed00_sup_span_singleton V a (Or.inl one_ne_zero)]; omega
      · refine ⟨V.map embed00 ⊔
            Submodule.span (ZMod 2) {Fin.snoc (Fin.snoc a 0) 1, Fin.snoc (Fin.snoc b 1) 0},
            ?_, ?_⟩
        · exact isMSubspace_concat4_of_forms
            (Or.inr (Or.inr (Or.inr (Or.inr ⟨V, a, b, h1, h2, h3, h4, hderiv, hsum, rfl⟩))))
        · rw [finrank_map_embed00_sup_span_pair]; omega
  rw [inCompletedMM_iff_exists_isMSubspace hf]
  constructor
  · intro hnot
    exact ⟨fun ha ↦ hnot (hpos.mpr (Or.inl ha)),
      fun hb ↦ hnot (hpos.mpr (Or.inr (Or.inl hb))),
      fun hc ↦ hnot (hpos.mpr (Or.inr (Or.inr hc)))⟩
  · rintro ⟨hna, hnb, hnc⟩ hex
    rcases hpos.mp hex with ha | hb | hc
    · exact hna ha
    · exact hnb hb
    · exact hnc hc

/-- When $f_1$ is bent (in particular when all $f_1, \dots, f_4$ are bent), the first
non-existence condition in `not_inCompletedMM_concat4_iff` holds automatically. -/
theorem cor_4concatenation_cond_a_of_isBent
    (f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2) (hf₁ : IsBent f₁) :
    ¬ ∃ V : Submodule (ZMod 2) (Fin n → ZMod 2),
      IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
        Module.finrank (ZMod 2) V = n / 2 + 1 := by
  rintro ⟨V, hV₁, _, _, _, hdim⟩
  have hle := finrank_le_half_of_isMSubspace hf₁ hV₁
  omega

/-- Simplified characterization of `¬ InCompletedMM (concat4 f₁ f₂ f₃ f₄)` when $f_1$ is
bent, omitting the automatically satisfied first condition. -/
theorem not_inCompletedMM_concat4_iff_of_isBent (hn2 : 2 ≤ n)
    {f₁ f₂ f₃ f₄ : (Fin n → ZMod 2) → ZMod 2}
    (hf : IsBent (concat4 f₁ f₂ f₃ f₄)) (hf₁ : IsBent f₁) :
    ¬ InCompletedMM (concat4 f₁ f₂ f₃ f₄) ↔
      (¬ ∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a : Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
          Module.finrank (ZMod 2) V = n / 2 ∧
          ((∀ v ∈ V, ∀ z,
              firstDeriv v f₁ z + firstDeriv v f₂ (z + a) = 0 ∧
              firstDeriv v f₃ z + firstDeriv v f₄ (z + a) = 0) ∨
           (∀ v ∈ V, ∀ z,
              firstDeriv v f₁ z + firstDeriv v f₃ (z + a) = 0 ∧
              firstDeriv v f₂ z + firstDeriv v f₄ (z + a) = 0) ∨
           (∀ v ∈ V, ∀ z,
              firstDeriv v f₁ z + firstDeriv v f₄ (z + a) = 0 ∧
              firstDeriv v f₂ z + firstDeriv v f₃ (z + a) = 0))) ∧
      (¬ ∃ (V : Submodule (ZMod 2) (Fin n → ZMod 2)) (a b : Fin n → ZMod 2),
        IsMSubspace f₁ V ∧ IsMSubspace f₂ V ∧ IsMSubspace f₃ V ∧ IsMSubspace f₄ V ∧
          Module.finrank (ZMod 2) V = n / 2 - 1 ∧
          (∀ v ∈ V, ∀ z,
            firstDeriv v f₁ z + firstDeriv v f₃ (z + a) = 0 ∧
            firstDeriv v f₂ z + firstDeriv v f₄ (z + a) = 0 ∧
            firstDeriv v f₁ z + firstDeriv v f₂ (z + b) = 0 ∧
            firstDeriv v f₃ z + firstDeriv v f₄ (z + b) = 0) ∧
          (∀ x, f₁ x + f₂ (x + b) + f₃ (x + a) + f₄ (x + a + b) = 0)) := by
  rw [not_inCompletedMM_concat4_iff hn2 hf,
    iff_true_intro (cor_4concatenation_cond_a_of_isBent f₁ f₂ f₃ f₄ hf₁), true_and]

end MSubspaceClassification

end Papers.arxiv_2404_16220
