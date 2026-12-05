module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanu Bera, Sugata Mandal, Soumendu Nandy,
   "Quantum Heisenberg Enveloping Algebra", arXiv:2402.03793, https://arxiv.org/abs/2402.03793.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.PolynomialIdentity.MinimalDegree
public import PaperLib.Algebra.PolynomialIdentity.Posner
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2402_03793.Defs
public import TauCeti.QuantumGroups.QuantumPlane.Basic

import Mathlib.LinearAlgebra.Dimension.Constructions
import TauCeti.Algebra.OreExtension.Triangular

/-!
# Domain, Prime, and PI Criterion for the Quantum Plane

This module establishes the foundational properties of the quantum plane $\mathcal{O}_c(k^2)$
(`TauCeti.QuantumPlane c`) needed across Sections 2.3, 6.1–6.2, and 9 of Bera, Mandal, and Nandy
(*Quantum Heisenberg Enveloping Algebras at roots of unity*, `arXiv:2402.03793v1`) under standard
Lean axioms:
- Domain, prime-ring, normality, and finite-type properties of `TauCeti.QuantumPlane c` for
  $c \ne 0$.
- Triviality of the center when $c$ is not a root of unity, yielding
  `Algebra.IsPI k (TauCeti.QuantumPlane c) ↔ IsOfFinOrder c`.
-/

public noncomputable section

namespace Papers.arxiv_2402_03793

/-! ### 1. Domain, center, and basis multiplication on `TauCeti.QuantumPlane` -/

section QuantumPlaneBasics
variable {k : Type*} [Field k]

/-- For $c \neq 0$, the twist $\sigma(y) = c y$ on $k[y]$ is injective. -/
theorem quantumPlane_twist_injective {c : k} (hc : c ≠ 0) :
    Function.Injective (TauCeti.QuantumPlane.twist c) := by
  have hinv : (TauCeti.QuantumPlane.twist c⁻¹).comp (TauCeti.QuantumPlane.twist c) =
      AlgHom.id k (Polynomial k) := by
    apply Polynomial.algHom_ext
    simp [TauCeti.QuantumPlane.twist_X, smul_smul, mul_inv_cancel₀ hc]
  exact Function.LeftInverse.injective fun f ↦ DFunLike.congr_fun hinv f

/-- For $c \neq 0$, `TauCeti.QuantumPlane c` is a domain. -/
theorem quantumPlane_isDomain {c : k} (hc : c ≠ 0) : IsDomain (TauCeti.QuantumPlane c) :=
  TauCeti.OreExtension.isDomain (quantumPlane_twist_injective hc)

/-- For $c \neq 0$, `TauCeti.QuantumPlane c` is a prime ring. -/
theorem quantumPlane_isPrimeRing {c : k} (hc : c ≠ 0) : IsPrimeRing (TauCeti.QuantumPlane c) :=
  @isPrimeRing_of_isDomain _ _ (quantumPlane_isDomain hc)

/-- `TauCeti.QuantumPlane c` is generated as a $k$-algebra by `x c` and `y c`. -/
theorem quantumPlane_adjoin_eq_top (c : k) :
    Algebra.adjoin k ({TauCeti.QuantumPlane.x c, TauCeti.QuantumPlane.y c} :
      Set (TauCeti.QuantumPlane c)) = ⊤ := by
  rw [eq_top_iff]; intro w _
  rw [← (TauCeti.QuantumPlane.basis c).linearCombination_repr w,
    Finsupp.linearCombination_apply, Finsupp.sum]
  refine Subalgebra.sum_mem _ fun ab _ ↦ Subalgebra.smul_mem _ ?_ _
  rw [TauCeti.QuantumPlane.basis_apply]
  exact Subalgebra.mul_mem _
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)
    (Subalgebra.pow_mem _ (Algebra.subset_adjoin (by simp)) _)

/-- `TauCeti.QuantumPlane c` is a finitely generated $k$-algebra. -/
theorem quantumPlane_finiteType (c : k) : Algebra.FiniteType k (TauCeti.QuantumPlane c) := by
  classical
  exact ⟨⟨{TauCeti.QuantumPlane.x c, TauCeti.QuantumPlane.y c}, by
    simpa using quantumPlane_adjoin_eq_top c⟩⟩

/-- Left multiplication by `x c` on the PBW basis element `basis c (j, r) = y^j x^r`. -/
theorem qp_x_mul_basis (c : k) (j r : ℕ) :
    TauCeti.QuantumPlane.x c * TauCeti.QuantumPlane.basis c (j, r) =
      c ^ j • TauCeti.QuantumPlane.basis c (j, r + 1) := by
  rw [TauCeti.QuantumPlane.x_eq_basis, TauCeti.QuantumPlane.basis_mul_basis, one_mul, zero_add,
    add_comm 1 r]

/-- Right multiplication by `x c` on the PBW basis element `basis c (j, r) = y^j x^r`. -/
theorem qp_basis_mul_x (c : k) (j r : ℕ) :
    TauCeti.QuantumPlane.basis c (j, r) * TauCeti.QuantumPlane.x c =
      TauCeti.QuantumPlane.basis c (j, r + 1) := by
  rw [TauCeti.QuantumPlane.x_eq_basis, TauCeti.QuantumPlane.basis_mul_basis, mul_zero, pow_zero,
    one_smul, add_zero]

/-- Left multiplication by `y c` on the PBW basis element `basis c (j, r) = y^j x^r`. -/
theorem qp_y_mul_basis (c : k) (j r : ℕ) :
    TauCeti.QuantumPlane.y c * TauCeti.QuantumPlane.basis c (j, r) =
      TauCeti.QuantumPlane.basis c (j + 1, r) := by
  rw [TauCeti.QuantumPlane.y_eq_basis, TauCeti.QuantumPlane.basis_mul_basis, zero_mul, pow_zero,
    one_smul, zero_add, add_comm 1 j]

/-- Right multiplication by `y c` on the PBW basis element `basis c (j, r) = y^j x^r`. -/
theorem qp_basis_mul_y (c : k) (j r : ℕ) :
    TauCeti.QuantumPlane.basis c (j, r) * TauCeti.QuantumPlane.y c =
      c ^ r • TauCeti.QuantumPlane.basis c (j + 1, r) := by
  rw [TauCeti.QuantumPlane.y_eq_basis, TauCeti.QuantumPlane.basis_mul_basis, mul_one, add_zero]

private lemma qp_isNormal_of_gen {c : k} {w : TauCeti.QuantumPlane c}
    (hx : (∃ b, w * TauCeti.QuantumPlane.x c = b * w) ∧
      (∃ d, TauCeti.QuantumPlane.x c * w = w * d))
    (hy : (∃ b, w * TauCeti.QuantumPlane.y c = b * w) ∧
      (∃ d, TauCeti.QuantumPlane.y c * w = w * d)) :
    Ring.IsNormalElement w := by
  have hAll : ∀ a : TauCeti.QuantumPlane c,
      (∃ b, w * a = b * w) ∧ (∃ d, a * w = w * d) := fun a ↦ by
    have ha : a ∈ Algebra.adjoin k
        ({TauCeti.QuantumPlane.x c, TauCeti.QuantumPlane.y c} : Set _) := by
      rw [quantumPlane_adjoin_eq_top]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem g hg => rcases hg with rfl | rfl <;> first | exact hx | exact hy
    | algebraMap s =>
      exact ⟨⟨algebraMap k _ s, (Algebra.commutes s w).symm⟩,
        ⟨algebraMap k _ s, Algebra.commutes s w⟩⟩
    | add _ _ _ _ h₁ h₂ =>
      rcases h₁ with ⟨⟨b₁, hb₁⟩, ⟨d₁, hd₁⟩⟩; rcases h₂ with ⟨⟨b₂, hb₂⟩, ⟨d₂, hd₂⟩⟩
      exact ⟨⟨b₁ + b₂, by rw [mul_add, hb₁, hb₂, add_mul]⟩,
        ⟨d₁ + d₂, by rw [add_mul, hd₁, hd₂, mul_add]⟩⟩
    | mul _ _ _ _ h₁ h₂ =>
      rcases h₁ with ⟨⟨b₁, hb₁⟩, ⟨d₁, hd₁⟩⟩; rcases h₂ with ⟨⟨b₂, hb₂⟩, ⟨d₂, hd₂⟩⟩
      exact ⟨⟨b₁ * b₂, by rw [← mul_assoc, hb₁, mul_assoc, hb₂, ← mul_assoc]⟩,
        ⟨d₁ * d₂, by rw [mul_assoc, hd₂, ← mul_assoc, hd₁, mul_assoc]⟩⟩
  exact ⟨fun a ↦ (hAll a).1, fun a ↦ (hAll a).2⟩

private lemma qp_y_mul_x {c : k} (hc : c ≠ 0) :
    TauCeti.QuantumPlane.y c * TauCeti.QuantumPlane.x c =
      c⁻¹ • (TauCeti.QuantumPlane.x c * TauCeti.QuantumPlane.y c) := by
  calc TauCeti.QuantumPlane.y c * TauCeti.QuantumPlane.x c
      = (c⁻¹ * c) • (TauCeti.QuantumPlane.y c * TauCeti.QuantumPlane.x c) := by
        rw [inv_mul_cancel₀ hc, one_smul]
    _ = c⁻¹ • (TauCeti.QuantumPlane.x c * TauCeti.QuantumPlane.y c) := by
        rw [mul_smul, TauCeti.QuantumPlane.x_mul_y]

/-- For $c \neq 0$, `x c` is a normal element of `TauCeti.QuantumPlane c`. -/
theorem qp_isNormalElement_x {c : k} (hc : c ≠ 0) :
    Ring.IsNormalElement (TauCeti.QuantumPlane.x c) :=
  qp_isNormal_of_gen ⟨⟨TauCeti.QuantumPlane.x c, rfl⟩, ⟨TauCeti.QuantumPlane.x c, rfl⟩⟩
    ⟨⟨c • TauCeti.QuantumPlane.y c, by rw [TauCeti.QuantumPlane.x_mul_y, smul_mul_assoc]⟩,
      ⟨c⁻¹ • TauCeti.QuantumPlane.y c, by rw [qp_y_mul_x hc, mul_smul_comm]⟩⟩

/-- For $c \neq 0$, `y c` is a normal element of `TauCeti.QuantumPlane c`. -/
theorem qp_isNormalElement_y {c : k} (hc : c ≠ 0) :
    Ring.IsNormalElement (TauCeti.QuantumPlane.y c) :=
  qp_isNormal_of_gen
    ⟨⟨c⁻¹ • TauCeti.QuantumPlane.x c, by rw [smul_mul_assoc, ← qp_y_mul_x hc]⟩,
      ⟨c • TauCeti.QuantumPlane.x c, by rw [TauCeti.QuantumPlane.x_mul_y, mul_smul_comm]⟩⟩
    ⟨⟨TauCeti.QuantumPlane.y c, rfl⟩, ⟨TauCeti.QuantumPlane.y c, rfl⟩⟩

/-- Commutation $x^r y = c^r y x^r$ in `TauCeti.QuantumPlane c`. -/
theorem qp_x_pow_mul_y (c : k) (r : ℕ) :
    TauCeti.QuantumPlane.x c ^ r * TauCeti.QuantumPlane.y c =
      c ^ r • (TauCeti.QuantumPlane.y c * TauCeti.QuantumPlane.x c ^ r) := by
  simpa using TauCeti.QuantumPlane.x_pow_mul_y_pow c r 1

/-- Commutation $x y^r = c^r y^r x$ in `TauCeti.QuantumPlane c`. -/
theorem qp_x_mul_y_pow (c : k) (r : ℕ) :
    TauCeti.QuantumPlane.x c * TauCeti.QuantumPlane.y c ^ r =
      c ^ r • (TauCeti.QuantumPlane.y c ^ r * TauCeti.QuantumPlane.x c) := by
  simpa using TauCeti.QuantumPlane.x_pow_mul_y_pow c 1 r

/-- If $c^r = 1$, then $(x\, c)^r$ lies in the center of `TauCeti.QuantumPlane c`. -/
theorem qp_x_pow_mem_center {c : k} {r : ℕ} (hcr : c ^ r = 1) :
    TauCeti.QuantumPlane.x c ^ r ∈ Subalgebra.center k (TauCeti.QuantumPlane c) := by
  rw [Subalgebra.mem_center_iff]; intro a
  have ha : a ∈ Algebra.adjoin k
      ({TauCeti.QuantumPlane.x c, TauCeti.QuantumPlane.y c} : Set _) := by
    rw [quantumPlane_adjoin_eq_top]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · rw [← pow_succ, ← pow_succ']
    · rw [qp_x_pow_mul_y, hcr, one_smul]
  | algebraMap s => exact Algebra.commutes s _
  | add _ _ _ _ h₁ h₂ => rw [add_mul, mul_add, h₁, h₂]
  | mul _ _ _ _ h₁ h₂ => rw [mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc]

/-- If $c^r = 1$, then $(y\, c)^r$ lies in the center of `TauCeti.QuantumPlane c`. -/
theorem qp_y_pow_mem_center {c : k} {r : ℕ} (hcr : c ^ r = 1) :
    TauCeti.QuantumPlane.y c ^ r ∈ Subalgebra.center k (TauCeti.QuantumPlane c) := by
  rw [Subalgebra.mem_center_iff]; intro a
  have ha : a ∈ Algebra.adjoin k
      ({TauCeti.QuantumPlane.x c, TauCeti.QuantumPlane.y c} : Set _) := by
    rw [quantumPlane_adjoin_eq_top]; trivial
  induction ha using Algebra.adjoin_induction with
  | mem g hg =>
    rcases hg with rfl | rfl
    · rw [qp_x_mul_y_pow, hcr, one_smul]
    · rw [← pow_succ, ← pow_succ']
  | algebraMap s => exact Algebra.commutes s _
  | add _ _ _ _ h₁ h₂ => rw [add_mul, mul_add, h₁, h₂]
  | mul _ _ _ _ h₁ h₂ => rw [mul_assoc, h₂, ← mul_assoc, h₁, mul_assoc]

end QuantumPlaneBasics

/-! ### 2. PI characterization of `TauCeti.QuantumPlane` -/

section QuantumPlanePI
variable {k : Type*} [Field k]

private lemma qp_basis_repr_sum {c : k} (s : Finset (ℕ × ℕ))
    (f : ℕ × ℕ → k) (g : ℕ × ℕ → ℕ × ℕ) (p : ℕ × ℕ) :
    (TauCeti.QuantumPlane.basis c).repr (∑ ab ∈ s, f ab • TauCeti.QuantumPlane.basis c (g ab)) p =
      ∑ ab ∈ s, f ab * if g ab = p then 1 else 0 := by
  rw [map_sum]; simp [Finsupp.single_apply]

private lemma qp_center_le_range_algebraMap {c : k} (hinf : ¬ IsOfFinOrder c)
    {w : TauCeti.QuantumPlane c} (hw : w ∈ Subring.center (TauCeti.QuantumPlane c)) :
    w ∈ Set.range (algebraMap k (TauCeti.QuantumPlane c)) := by
  have hpow : ∀ n : ℕ, 0 < n → c ^ n ≠ 1 := fun n hn h1 ↦
    hinf (isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, h1⟩)
  have hxw : TauCeti.QuantumPlane.x c * w = w * TauCeti.QuantumPlane.x c :=
    Subring.mem_center_iff.mp hw (TauCeti.QuantumPlane.x c)
  have hyw : TauCeti.QuantumPlane.y c * w = w * TauCeti.QuantumPlane.y c :=
    Subring.mem_center_iff.mp hw (TauCeti.QuantumPlane.y c)
  have hrepr_xr : ∀ j r : ℕ,
      (TauCeti.QuantumPlane.basis c).repr (TauCeti.QuantumPlane.x c * w) (j, r + 1) =
        c ^ j * (TauCeti.QuantumPlane.basis c).repr w (j, r) := fun j r ↦ by
    have hsum : TauCeti.QuantumPlane.x c * w =
        ∑ ab ∈ ((TauCeti.QuantumPlane.basis c).repr w).support,
          (c ^ ab.1 * (TauCeti.QuantumPlane.basis c).repr w ab) •
            TauCeti.QuantumPlane.basis c (ab.1, ab.2 + 1) := by
      conv_lhs =>
        rw [← (TauCeti.QuantumPlane.basis c).linearCombination_repr w,
          Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      have hab : TauCeti.QuantumPlane.basis c ab = TauCeti.QuantumPlane.basis c (ab.1, ab.2) :=
        rfl
      rw [mul_smul_comm, hab, qp_x_mul_basis, smul_smul, mul_comm]
    rw [hsum, qp_basis_repr_sum, Finset.sum_eq_single (j, r)]
    · simp
    · rintro ⟨a, b⟩ _ hne; split_ifs with heq
      · rw [Prod.ext_iff] at heq; dsimp at heq
        exact absurd (Prod.ext (by omega) (by omega)) hne
      · simp
    · intro hnot
      have h0 : (TauCeti.QuantumPlane.basis c).repr w (j, r) = 0 :=
        Finsupp.notMem_support_iff.mp hnot
      simp [h0]
  have hrepr_rx : ∀ j r : ℕ,
      (TauCeti.QuantumPlane.basis c).repr (w * TauCeti.QuantumPlane.x c) (j, r + 1) =
        (TauCeti.QuantumPlane.basis c).repr w (j, r) := fun j r ↦ by
    have hsum : w * TauCeti.QuantumPlane.x c =
        ∑ ab ∈ ((TauCeti.QuantumPlane.basis c).repr w).support,
          (TauCeti.QuantumPlane.basis c).repr w ab •
            TauCeti.QuantumPlane.basis c (ab.1, ab.2 + 1) := by
      conv_lhs =>
        rw [← (TauCeti.QuantumPlane.basis c).linearCombination_repr w,
          Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      have hab : TauCeti.QuantumPlane.basis c ab = TauCeti.QuantumPlane.basis c (ab.1, ab.2) :=
        rfl
      rw [smul_mul_assoc, hab, qp_basis_mul_x]
    rw [hsum, qp_basis_repr_sum, Finset.sum_eq_single (j, r)]
    · simp
    · rintro ⟨a, b⟩ _ hne; split_ifs with heq
      · rw [Prod.ext_iff] at heq; dsimp at heq
        exact absurd (Prod.ext (by omega) (by omega)) hne
      · simp
    · intro hnot
      have h0 : (TauCeti.QuantumPlane.basis c).repr w (j, r) = 0 :=
        Finsupp.notMem_support_iff.mp hnot
      simp [h0]
  have hrepr_yr : ∀ j r : ℕ,
      (TauCeti.QuantumPlane.basis c).repr (TauCeti.QuantumPlane.y c * w) (j + 1, r) =
        (TauCeti.QuantumPlane.basis c).repr w (j, r) := fun j r ↦ by
    have hsum : TauCeti.QuantumPlane.y c * w =
        ∑ ab ∈ ((TauCeti.QuantumPlane.basis c).repr w).support,
          (TauCeti.QuantumPlane.basis c).repr w ab •
            TauCeti.QuantumPlane.basis c (ab.1 + 1, ab.2) := by
      conv_lhs =>
        rw [← (TauCeti.QuantumPlane.basis c).linearCombination_repr w,
          Finsupp.linearCombination_apply, Finsupp.sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      have hab : TauCeti.QuantumPlane.basis c ab = TauCeti.QuantumPlane.basis c (ab.1, ab.2) :=
        rfl
      rw [mul_smul_comm, hab, qp_y_mul_basis]
    rw [hsum, qp_basis_repr_sum, Finset.sum_eq_single (j, r)]
    · simp
    · rintro ⟨a, b⟩ _ hne; split_ifs with heq
      · rw [Prod.ext_iff] at heq; dsimp at heq
        exact absurd (Prod.ext (by omega) (by omega)) hne
      · simp
    · intro hnot
      have h0 : (TauCeti.QuantumPlane.basis c).repr w (j, r) = 0 :=
        Finsupp.notMem_support_iff.mp hnot
      simp [h0]
  have hrepr_ry : ∀ j r : ℕ,
      (TauCeti.QuantumPlane.basis c).repr (w * TauCeti.QuantumPlane.y c) (j + 1, r) =
        c ^ r * (TauCeti.QuantumPlane.basis c).repr w (j, r) := fun j r ↦ by
    have hsum : w * TauCeti.QuantumPlane.y c =
        ∑ ab ∈ ((TauCeti.QuantumPlane.basis c).repr w).support,
          (c ^ ab.2 * (TauCeti.QuantumPlane.basis c).repr w ab) •
            TauCeti.QuantumPlane.basis c (ab.1 + 1, ab.2) := by
      conv_lhs =>
        rw [← (TauCeti.QuantumPlane.basis c).linearCombination_repr w,
          Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ab _ ↦ ?_
      have hab : TauCeti.QuantumPlane.basis c ab = TauCeti.QuantumPlane.basis c (ab.1, ab.2) :=
        rfl
      rw [smul_mul_assoc, hab, qp_basis_mul_y, smul_smul, mul_comm]
    rw [hsum, qp_basis_repr_sum, Finset.sum_eq_single (j, r)]
    · simp
    · rintro ⟨a, b⟩ _ hne; split_ifs with heq
      · rw [Prod.ext_iff] at heq; dsimp at heq
        exact absurd (Prod.ext (by omega) (by omega)) hne
      · simp
    · intro hnot
      have h0 : (TauCeti.QuantumPlane.basis c).repr w (j, r) = 0 :=
        Finsupp.notMem_support_iff.mp hnot
      simp [h0]
  have hcoeff0 : ∀ ab : ℕ × ℕ, ab ≠ (0, 0) →
      (TauCeti.QuantumPlane.basis c).repr w ab = 0 := fun ⟨j, r⟩ hab ↦ by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · have hr : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ hab (Prod.ext rfl h0)
      have heq := congrArg (fun u ↦ (TauCeti.QuantumPlane.basis c).repr u (0 + 1, r)) hyw
      rw [hrepr_yr, hrepr_ry] at heq
      have hsub : (c ^ r - 1) * (TauCeti.QuantumPlane.basis c).repr w (0, r) = 0 := by
        linear_combination -heq
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hpow r hr))
    · have heq := congrArg (fun u ↦ (TauCeti.QuantumPlane.basis c).repr u (j, r + 1)) hxw
      rw [hrepr_xr, hrepr_rx] at heq
      have hsub : (c ^ j - 1) * (TauCeti.QuantumPlane.basis c).repr w (j, r) = 0 := by
        linear_combination heq
      exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr (hpow j hj))
  refine ⟨(TauCeti.QuantumPlane.basis c).repr w (0, 0), ?_⟩
  conv_rhs =>
    rw [← (TauCeti.QuantumPlane.basis c).linearCombination_repr w,
      Finsupp.linearCombination_apply, Finsupp.sum]
  rw [Finset.sum_eq_single (0, 0)]
  · rw [Algebra.algebraMap_eq_smul_one, TauCeti.QuantumPlane.basis_zero_zero]
  · intro ab _ hne; rw [hcoeff0 ab hne, zero_smul]
  · intro hnot
    have h0 : (TauCeti.QuantumPlane.basis c).repr w (0, 0) = 0 :=
      Finsupp.notMem_support_iff.mp hnot
    simp [h0]

private lemma qp_not_finite (c : k) : ¬ Module.Finite k (TauCeti.QuantumPlane c) := fun hfin ↦ by
  let N := Module.finrank k (TauCeti.QuantumPlane c) + 1
  have hv : LinearIndependent k (fun i : Fin N ↦ TauCeti.QuantumPlane.basis c (i.1, 0)) :=
    (TauCeti.QuantumPlane.basis c).linearIndependent.comp (fun i : Fin N ↦ (i.1, 0))
      fun i j h ↦ Fin.ext (congrArg Prod.fst h)
  have hle := hv.fintype_card_le_finrank
  simp only [Fintype.card_fin, N] at hle; omega

/-- For $c \neq 0$, `TauCeti.QuantumPlane c` is a PI algebra iff $c$ is a root of unity. -/
theorem quantumPlane_isPI_iff {c : k} (hc : c ≠ 0) :
    Algebra.IsPI k (TauCeti.QuantumPlane c) ↔ IsOfFinOrder c := by
  classical
  constructor
  · intro hPI
    by_contra hinf
    let A := TauCeti.QuantumPlane c
    let _ : IsDomain A := quantumPlane_isDomain hc
    let _ : IsPrimeRing A := quantumPlane_isPrimeRing hc
    have _ : Algebra.IsPI ℤ A := (IsPrimeRing.isPI_int_iff_isPI_field k).mpr hPI
    let Q := IsPrimeRing.PosnerQuotient A
    let ZQ := Subring.center Q
    let _ : Field ZQ := IsPrimeRing.isField_center_posnerQuotient.toField
    obtain ⟨_, hfinZQ, _, _, _, _⟩ := IsPrimeRing.posner_theorem (A := A)
    let ι : A →ₐ[k] Q :=
      { toRingHom := OreLocalization.numeratorRingHom, commutes' := fun _ ↦ rfl }
    have hι_inj : Function.Injective ι := IsPrimeRing.numeratorRingHom_centerNonZero_injective A
    let φ : k →+* ZQ :=
      { toFun := fun a ↦ ⟨ι (algebraMap k A a), OreLocalization.numeratorRingHom_mem_center
          (Subring.mem_center_iff.mpr fun _ ↦ (Algebra.commutes a _).symm)⟩
        map_one' := Subtype.ext (by simp)
        map_mul' := fun a b ↦ Subtype.ext (by simp [map_mul])
        map_zero' := Subtype.ext (by simp)
        map_add' := fun a b ↦ Subtype.ext (by simp [map_add]) }
    have hφ_surj : Function.Surjective φ := fun ⟨q, hq⟩ ↦ by
      induction q using OreLocalization.ind with | _ t s =>
      have ht_cent : t ∈ Subring.center A :=
        (IsPrimeRing.oreDiv_mem_center_posnerQuotient_iff A t s).mp hq
      obtain ⟨a, ha⟩ := qp_center_le_range_algebraMap hinf ht_cent
      obtain ⟨b, hb⟩ := qp_center_le_range_algebraMap hinf
        ((IsPrimeRing.mem_centerNonZero_iff A).mp s.2).1
      have hb0 : b ≠ 0 := fun h0 ↦ ((IsPrimeRing.mem_centerNonZero_iff A).mp s.2).2
        (by rw [← hb, h0, map_zero])
      let sZ : ZQ := ⟨OreLocalization.numeratorRingHom (s : A),
        OreLocalization.numeratorRingHom_mem_center
          ((IsPrimeRing.mem_centerNonZero_iff A).mp s.2).1⟩
      have hsZ0 : sZ ≠ 0 := fun h0 ↦ ((IsPrimeRing.mem_centerNonZero_iff A).mp s.2).2
        (hι_inj ((congrArg Subtype.val h0).trans (map_zero _).symm))
      have h1s : sZ⁻¹.1 * sZ.1 = 1 := congrArg Subtype.val (inv_mul_cancel₀ hsZ0)
      refine ⟨a / b, Subtype.ext ?_⟩
      change ι (algebraMap k A (a / b)) = t /ₒ s
      calc ι (algebraMap k A (a / b))
          = (sZ⁻¹.1 * sZ.1) * ι (algebraMap k A (a / b)) := by rw [h1s, one_mul]
        _ = sZ⁻¹.1 * OreLocalization.numeratorRingHom ((s : A) * algebraMap k A (a / b)) := by
            rw [mul_assoc, map_mul]; rfl
        _ = sZ⁻¹.1 * OreLocalization.numeratorRingHom t := by
            rw [← hb, ← map_mul, mul_div_cancel₀ a hb0, ha]
        _ = sZ⁻¹.1 * (sZ.1 * (t /ₒ s)) := by
            rw [← OreLocalization.numeratorRingHom_coe_mul_oreDiv
              (S := IsPrimeRing.centerNonZero A) t s]
        _ = t /ₒ s := by rw [← mul_assoc, h1s, one_mul]
    have hfinK : Module.Finite k Q := by
      obtain ⟨S, hS⟩ := hfinZQ.fg_top
      refine ⟨⟨S, eq_top_iff.mpr fun q _ ↦ ?_⟩⟩
      have hmem : q ∈ Submodule.span ZQ (S : Set Q) := by rw [hS]; trivial
      refine Submodule.span_induction (fun x hx ↦ Submodule.subset_span hx)
        (zero_mem _) (fun _ _ _ _ ↦ Submodule.add_mem _) (fun z x _ hx ↦ ?_) hmem
      obtain ⟨a, rfl⟩ := hφ_surj z
      have hsmul : φ a • x = a • x := by
        change (φ a).1 * x = a • x
        exact (Algebra.smul_def a x).symm
      rw [hsmul]
      exact Submodule.smul_mem _ a hx
    exact qp_not_finite c (Module.Finite.of_injective ι.toLinearMap hι_inj)
  · intro hfin
    obtain ⟨r, hr0, hcr⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    let yr := TauCeti.QuantumPlane.y c ^ r
    let xr := TauCeti.QuantumPlane.x c ^ r
    let C : Subring (TauCeti.QuantumPlane c) :=
      Subring.closure (Set.range (algebraMap k (TauCeti.QuantumPlane c)) ∪ {yr, xr})
    have hC_cent : C ≤ Subring.center (TauCeti.QuantumPlane c) := by
      rw [Subring.closure_le]; rintro u (⟨a, rfl⟩ | rfl | rfl)
      · exact Subring.mem_center_iff.mpr fun _ ↦ (Algebra.commutes a _).symm
      · exact qp_y_pow_mem_center hcr
      · exact qp_x_pow_mem_center hcr
    let s : Finset (TauCeti.QuantumPlane c) :=
      Finset.image (fun ij : Fin r × Fin r ↦ TauCeti.QuantumPlane.basis c (ij.1.1, ij.2.1))
        Finset.univ
    have _ : Module.Finite C (TauCeti.QuantumPlane c) := by
      refine ⟨⟨s, eq_top_iff.mpr fun w _ ↦ ?_⟩⟩
      rw [← (TauCeti.QuantumPlane.basis c).linearCombination_repr w,
        Finsupp.linearCombination_apply, Finsupp.sum]
      refine Submodule.sum_mem _ fun ⟨a, b⟩ _ ↦ ?_
      let coeffC : C := ⟨algebraMap k _ ((TauCeti.QuantumPlane.basis c).repr w (a, b)) *
          yr ^ (a / r) * xr ^ (b / r),
        C.mul_mem (C.mul_mem (Subring.subset_closure (Or.inl ⟨_, rfl⟩))
          (C.pow_mem (Subring.subset_closure (Or.inr (Or.inl rfl))) _))
          (C.pow_mem (Subring.subset_closure (Or.inr (Or.inr rfl))) _)⟩
      have h_alg : ((TauCeti.QuantumPlane.basis c).repr w (a, b)) •
          TauCeti.QuantumPlane.basis c (a, b) =
          coeffC • TauCeti.QuantumPlane.basis c (a % r, b % r) := by
        change _ = algebraMap k _ _ * yr ^ (a / r) * xr ^ (b / r) *
          TauCeti.QuantumPlane.basis c (a % r, b % r)
        rw [Algebra.smul_def, TauCeti.QuantumPlane.basis_apply, TauCeti.QuantumPlane.basis_apply,
          mul_assoc, mul_assoc]
        congr 1
        have hxcomm : (TauCeti.QuantumPlane.x c ^ r) ^ (b / r) *
            TauCeti.QuantumPlane.y c ^ (a % r) =
            TauCeti.QuantumPlane.y c ^ (a % r) * (TauCeti.QuantumPlane.x c ^ r) ^ (b / r) :=
          (Subalgebra.mem_center_iff.mp
            (Subalgebra.pow_mem _ (qp_x_pow_mem_center hcr) (b / r)) _).symm
        calc TauCeti.QuantumPlane.y c ^ a * TauCeti.QuantumPlane.x c ^ b
            = ((TauCeti.QuantumPlane.y c ^ r) ^ (a / r) * TauCeti.QuantumPlane.y c ^ (a % r)) *
                ((TauCeti.QuantumPlane.x c ^ r) ^ (b / r) *
                  TauCeti.QuantumPlane.x c ^ (b % r)) := by
              rw [← pow_mul, ← pow_add, Nat.div_add_mod, ← pow_mul, ← pow_add, Nat.div_add_mod]
          _ = yr ^ (a / r) * (((TauCeti.QuantumPlane.x c ^ r) ^ (b / r) *
                  TauCeti.QuantumPlane.y c ^ (a % r)) * TauCeti.QuantumPlane.x c ^ (b % r)) := by
              rw [hxcomm]; simp only [yr, mul_assoc]
          _ = yr ^ (a / r) * (xr ^ (b / r) *
                (TauCeti.QuantumPlane.y c ^ (a % r) * TauCeti.QuantumPlane.x c ^ (b % r))) := by
              simp only [xr, mul_assoc]
      rw [h_alg]
      exact Submodule.smul_mem _ _ (Submodule.subset_span
        (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(⟨a % r, Nat.mod_lt _ hr0⟩,
          ⟨b % r, Nat.mod_lt _ hr0⟩), Finset.mem_univ _, rfl⟩)))
    exact Algebra.isPI_of_finite_subring_le_center k C hC_cent

end QuantumPlanePI

end Papers.arxiv_2402_03793
