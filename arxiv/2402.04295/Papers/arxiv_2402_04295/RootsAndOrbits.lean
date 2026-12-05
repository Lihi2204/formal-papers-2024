module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Joaquín Bernal, Diana H.
   Bueno-Carreño, Juan Jacobo Simón, "Constructions of Abelian Codes multiplying dimension of
   cyclic codes", arXiv:2402.04295 (v1), https://arxiv.org/abs/2402.04295. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_04295.GroupAlgebras
public import PaperLib.NumberTheory.Cyclotomic.Coset

/-!
# Section 2 (Part 1b): Primitive Roots of Unity, Defining Sets, $q$-Orbits, and Galois Descent

This module formalizes roots of unity, character orthogonality, root evaluation, defining sets,
$q$-orbits, and Frobenius invariance from Section 2 (`\label{preliminares}`, lines 110–118) of
José Joaquín Bernal, Diana H. Bueno-Carreño, and Juan Jacobo Simón, *"Constructions of Abelian
Codes multiplying dimension of cyclic codes"* (`arXiv:2402.04295v1`).
-/

public section

open Finset Polynomial

namespace Papers.arxiv_2402_04295

/-! ### Modular root powers, character orthogonality, evaluation, and defining sets -/

section RootsAndDefiningSets

variable {F L : Type*} [CommRing F] [Field L] [Algebra F L] {r r₁ r₂ : ℕ}

/-- Power $\alpha^{\overline{x}}$ of an element $\alpha \in L$ by an exponent $x \in \mathbb{Z}_r$
via its canonical representative `x.val ∈ {0, …, r - 1}`. -/
def zmodPow (α : L) (x : ZMod r) : L :=
  α ^ x.val

/-- Defining equation for `zmodPow`. -/
theorem zmodPow_def (α : L) (x : ZMod r) :
    zmodPow α x = α ^ x.val := (rfl)

@[simp]
theorem zmodPow_zero (α : L) :
    zmodPow α (0 : ZMod r) = 1 := by
  simp [zmodPow]

theorem zmodPow_natCast {α : L} (hα : α ^ r = 1) (n : ℕ) :
    zmodPow α (n : ZMod r) = α ^ n := by
  rw [zmodPow_def, ZMod.val_natCast]
  conv_rhs => rw [← Nat.mod_add_div n r]
  rw [pow_add, pow_mul, hα, one_pow, mul_one]

theorem zmodPow_add [NeZero r] {α : L} (hα : α ^ r = 1) (x y : ZMod r) :
    zmodPow α (x + y) = zmodPow α x * zmodPow α y := by
  have hxy : x + y = ((x.val + y.val : ℕ) : ZMod r) := by
    rw [Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hxy, zmodPow_natCast hα, pow_add, zmodPow_def, zmodPow_def]

theorem zmodPow_mul [NeZero r] {α : L} (hα : α ^ r = 1) (x y : ZMod r) :
    zmodPow α (x * y) = (zmodPow α x) ^ y.val := by
  have hxy : x * y = ((x.val * y.val : ℕ) : ZMod r) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  rw [hxy, zmodPow_natCast hα, pow_mul, zmodPow_def]

theorem zmodPow_pow_nat [NeZero r] {α : L} (hα : α ^ r = 1) (x : ZMod r) (k : ℕ) :
    (zmodPow α x) ^ k = zmodPow α (x * (k : ZMod r)) := by
  rw [zmodPow_def, ← pow_mul, ← zmodPow_natCast hα (x.val * k), Nat.cast_mul,
    ZMod.natCast_zmod_val]

theorem zmodPow_neg [NeZero r] {α : L} (hα : α ^ r = 1) (x : ZMod r) :
    zmodPow α (-x) = (zmodPow α x)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← zmodPow_add hα, add_neg_cancel, zmodPow_zero]

theorem zmodPow_ne_zero [NeZero r] {α : L} (hα : α ^ r = 1) (x : ZMod r) :
    zmodPow α x ≠ 0 := by
  intro h0
  have h1 : zmodPow α x * zmodPow α (-x) = 1 := by
    rw [← zmodPow_add hα, add_neg_cancel, zmodPow_zero]
  rw [h0, zero_mul] at h1
  exact zero_ne_one h1

theorem zmodPow_eq_one_iff [NeZero r] {α : L} (hα : IsPrimitiveRoot α r) (x : ZMod r) :
    zmodPow α x = 1 ↔ x = 0 := by
  rw [zmodPow_def, hα.pow_eq_one_iff_dvd]
  constructor
  · intro hdvd
    have hval : x.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd x.val_lt
    exact (ZMod.val_eq_zero x).mp hval
  · rintro rfl
    simp

theorem zmodPow_injective [NeZero r] {α : L} (hα : IsPrimitiveRoot α r) :
    Function.Injective (zmodPow α : ZMod r → L) := by
  intro x y hxy
  have h1 : zmodPow α (x - y) = 1 := by
    rw [sub_eq_add_neg, zmodPow_add hα.pow_eq_one, zmodPow_neg hα.pow_eq_one, hxy,
      mul_inv_cancel₀ (zmodPow_ne_zero hα.pow_eq_one y)]
  exact sub_eq_zero.mp ((zmodPow_eq_one_iff hα (x - y)).mp h1)

/-- Character orthogonality for primitive $r$-th roots of unity over `ZMod r`:
$\sum_{a \in \mathbb{Z}_r} \alpha^{x a} = r$ if $x = 0$, and $0$ otherwise. -/
theorem sum_zmodPow_mul [NeZero r] {α : L} (hα : IsPrimitiveRoot α r) (x : ZMod r) :
    (∑ a : ZMod r, zmodPow α (x * a)) = if x = 0 then (r : L) else 0 := by
  split_ifs with hx
  · subst hx
    simp [ZMod.card]
  · have hmul :
        zmodPow α x * (∑ a : ZMod r, zmodPow α (x * a)) =
          ∑ a : ZMod r, zmodPow α (x * a) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod r)) _ _ fun a ↦ ?_
      change zmodPow α x * zmodPow α (x * a) = zmodPow α (x * (a + 1))
      rw [mul_add, mul_one, zmodPow_add hα.pow_eq_one, mul_comm]
    have hsub : (zmodPow α x - 1) * (∑ a : ZMod r, zmodPow α (x * a)) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    rcases mul_eq_zero.mp hsub with h1 | h2
    · exact absurd ((zmodPow_eq_one_iff hα x).mp (sub_eq_zero.mp h1)) hx
    · exact h2

/-- A pair $\hat\alpha = (\alpha, \beta) \in L \times L$ belongs to $U = U_{r_1} \times U_{r_2}$ if
$\alpha$ is a primitive $r_1$-th root of unity and $\beta$ is a primitive $r_2$-th root of
unity. -/
def IsBivariatePrimitiveRoot (r₁ r₂ : ℕ) (αp : L × L) : Prop :=
  IsPrimitiveRoot αp.1 r₁ ∧ IsPrimitiveRoot αp.2 r₂

/-- Defining equation for `IsBivariatePrimitiveRoot`. -/
theorem isBivariatePrimitiveRoot_def (r₁ r₂ : ℕ) (αp : L × L) :
    IsBivariatePrimitiveRoot r₁ r₂ αp ↔ IsPrimitiveRoot αp.1 r₁ ∧ IsPrimitiveRoot αp.2 r₂ :=
  Iff.rfl

/-- Evaluation $f(\alpha^a)$ of $f \in F(r)$ at $\alpha^a$ ($a \in \mathbb{Z}_r$). -/
def evalAtRoot1D [NeZero r] (f : CyclicGroupAlg F r) (α : L) (a : ZMod r) : L :=
  ∑ i : ZMod r, algebraMap F L (f.coeff i) * zmodPow α (i * a)

/-- Defining equation for `evalAtRoot1D`. -/
theorem evalAtRoot1D_def [NeZero r] (f : CyclicGroupAlg F r) (α : L) (a : ZMod r) :
    evalAtRoot1D f α a = ∑ i : ZMod r, algebraMap F L (f.coeff i) * zmodPow α (i * a) := (rfl)

@[simp]
theorem evalAtRoot1D_zero [NeZero r] (α : L) (a : ZMod r) :
    evalAtRoot1D (0 : CyclicGroupAlg F r) α a = 0 := by
  simp [evalAtRoot1D_def]

@[simp]
theorem evalAtRoot1D_add [NeZero r] (f g : CyclicGroupAlg F r) (α : L) (a : ZMod r) :
    evalAtRoot1D (f + g) α a = evalAtRoot1D f α a + evalAtRoot1D g α a := by
  simp only [evalAtRoot1D_def, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul,
    Finset.sum_add_distrib]

@[simp]
theorem evalAtRoot1D_smul [NeZero r] (c : F) (f : CyclicGroupAlg F r) (α : L) (a : ZMod r) :
    evalAtRoot1D (c • f) α a = algebraMap F L c * evalAtRoot1D f α a := by
  simp only [evalAtRoot1D_def, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    map_mul, mul_assoc, ← Finset.mul_sum]

@[simp]
theorem evalAtRoot1D_single [NeZero r] (i : ZMod r) (c : F) (α : L) (a : ZMod r) :
    evalAtRoot1D (AddMonoidAlgebra.single i c) α a = algebraMap F L c * zmodPow α (i * a) := by
  classical
  rw [evalAtRoot1D_def, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hj, map_zero, zero_mul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- Evaluation $f(\alpha^a, \beta^b)$ of $f \in F(r_1, r_2)$ at $(\alpha^a, \beta^b)$ for
$\hat\alpha = (\alpha, \beta)$ and $(a, b) \in \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$. -/
def evalAtRoot2D [NeZero r₁] [NeZero r₂] (f : AbelianGroupAlg F r₁ r₂)
    (αp : L × L) (p : ZMod r₁ × ZMod r₂) : L :=
  ∑ ij : ZMod r₁ × ZMod r₂,
    algebraMap F L (f.coeff ij) * zmodPow αp.1 (ij.1 * p.1) * zmodPow αp.2 (ij.2 * p.2)

/-- Defining equation for `evalAtRoot2D`. -/
theorem evalAtRoot2D_def [NeZero r₁] [NeZero r₂] (f : AbelianGroupAlg F r₁ r₂)
    (αp : L × L) (p : ZMod r₁ × ZMod r₂) :
    evalAtRoot2D f αp p =
      ∑ ij : ZMod r₁ × ZMod r₂,
        algebraMap F L (f.coeff ij) * zmodPow αp.1 (ij.1 * p.1) * zmodPow αp.2 (ij.2 * p.2) :=
  (rfl)

@[simp]
theorem evalAtRoot2D_zero [NeZero r₁] [NeZero r₂] (αp : L × L) (p : ZMod r₁ × ZMod r₂) :
    evalAtRoot2D (0 : AbelianGroupAlg F r₁ r₂) αp p = 0 := by
  simp [evalAtRoot2D_def]

@[simp]
theorem evalAtRoot2D_add [NeZero r₁] [NeZero r₂] (f g : AbelianGroupAlg F r₁ r₂)
    (αp : L × L) (p : ZMod r₁ × ZMod r₂) :
    evalAtRoot2D (f + g) αp p = evalAtRoot2D f αp p + evalAtRoot2D g αp p := by
  simp only [evalAtRoot2D_def, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add, add_mul,
    Finset.sum_add_distrib]

@[simp]
theorem evalAtRoot2D_smul [NeZero r₁] [NeZero r₂] (c : F) (f : AbelianGroupAlg F r₁ r₂)
    (αp : L × L) (p : ZMod r₁ × ZMod r₂) :
    evalAtRoot2D (c • f) αp p = algebraMap F L c * evalAtRoot2D f αp p := by
  simp only [evalAtRoot2D_def, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
    map_mul, mul_assoc, ← Finset.mul_sum]

@[simp]
theorem evalAtRoot2D_single [NeZero r₁] [NeZero r₂] (ij : ZMod r₁ × ZMod r₂) (c : F)
    (αp : L × L) (p : ZMod r₁ × ZMod r₂) :
    evalAtRoot2D (AddMonoidAlgebra.single ij c) αp p =
      algebraMap F L c * zmodPow αp.1 (ij.1 * p.1) * zmodPow αp.2 (ij.2 * p.2) := by
  classical
  rw [evalAtRoot2D_def, Finset.sum_eq_single ij]
  · simp
  · intro kl _ hkl
    rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hkl, map_zero, zero_mul,
      zero_mul]
  · intro hij
    exact absurd (Finset.mem_univ ij) hij

theorem evalAtRoot1D_mul [NeZero r] {α : L} (hα : α ^ r = 1)
    (f g : CyclicGroupAlg F r) (a : ZMod r) :
    evalAtRoot1D (f * g) α a = evalAtRoot1D f α a * evalAtRoot1D g α a := by
  classical
  have hdecomp : ∀ h : CyclicGroupAlg F r,
      h = ∑ i : ZMod r, AddMonoidAlgebra.single i (h.coeff i) := by
    intro h
    ext i
    simp [AddMonoidAlgebra.coeff_sum]
  have hsum : ∀ (s : Finset (ZMod r)) (F_s : ZMod r → CyclicGroupAlg F r),
      evalAtRoot1D (∑ x ∈ s, F_s x) α a = ∑ x ∈ s, evalAtRoot1D (F_s x) α a := by
    intro s F_s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih => rw [Finset.sum_insert hx, evalAtRoot1D_add, ih, Finset.sum_insert hx]
  conv_lhs => rw [hdecomp f, hdecomp g]
  rw [Finset.sum_mul, hsum]
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext i
    rw [hsum]
  rw [evalAtRoot1D_def, evalAtRoot1D_def, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [AddMonoidAlgebra.single_mul_single, evalAtRoot1D_single, map_mul, add_mul, zmodPow_add hα]
  ring

theorem evalAtRoot2D_mul [NeZero r₁] [NeZero r₂] {αp : L × L}
    (h1 : αp.1 ^ r₁ = 1) (h2 : αp.2 ^ r₂ = 1)
    (f g : AbelianGroupAlg F r₁ r₂) (p : ZMod r₁ × ZMod r₂) :
    evalAtRoot2D (f * g) αp p = evalAtRoot2D f αp p * evalAtRoot2D g αp p := by
  classical
  have hdecomp : ∀ h : AbelianGroupAlg F r₁ r₂,
      h = ∑ ij : ZMod r₁ × ZMod r₂, AddMonoidAlgebra.single ij (h.coeff ij) := by
    intro h
    ext ij
    simp [AddMonoidAlgebra.coeff_sum]
  have hsum : ∀ (s : Finset (ZMod r₁ × ZMod r₂))
      (F_s : ZMod r₁ × ZMod r₂ → AbelianGroupAlg F r₁ r₂),
      evalAtRoot2D (∑ x ∈ s, F_s x) αp p = ∑ x ∈ s, evalAtRoot2D (F_s x) αp p := by
    intro s F_s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert x s hx ih => rw [Finset.sum_insert hx, evalAtRoot2D_add, ih, Finset.sum_insert hx]
  conv_lhs => rw [hdecomp f, hdecomp g]
  rw [Finset.sum_mul, hsum]
  simp only [Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext ij
    rw [hsum]
  rw [evalAtRoot2D_def, evalAtRoot2D_def, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ Finset.sum_congr rfl fun kl _ ↦ ?_
  rw [AddMonoidAlgebra.single_mul_single, evalAtRoot2D_single, map_mul]
  change algebraMap F L (f.coeff ij) * algebraMap F L (g.coeff kl) *
      zmodPow αp.1 ((ij.1 + kl.1) * p.1) * zmodPow αp.2 ((ij.2 + kl.2) * p.2) = _
  rw [add_mul, add_mul, zmodPow_add h1, zmodPow_add h2]
  ring

/-- The defining set $\mathcal{D}_\alpha(C) = \{a \in \mathbb{Z}_r \mid c(\alpha^a) = 0,\,
\forall c \in C\}$ of a cyclic code $C$ with respect to $\alpha$. -/
noncomputable def definingSet1D [NeZero r] (α : L) (C : CyclicIdealCode F r) : Finset (ZMod r) := by
  classical
  exact Finset.univ.filter (fun a : ZMod r ↦ ∀ c ∈ C, evalAtRoot1D c α a = 0)

/-- Defining equation for `definingSet1D`. -/
theorem definingSet1D_def [NeZero r] (α : L) (C : CyclicIdealCode F r) :
    definingSet1D α C = by
      classical
      exact Finset.univ.filter (fun a : ZMod r ↦ ∀ c ∈ C, evalAtRoot1D c α a = 0) := (rfl)

@[simp, grind =]
theorem mem_definingSet1D_iff [NeZero r] {α : L} {C : CyclicIdealCode F r} {a : ZMod r} :
    a ∈ definingSet1D α C ↔ ∀ c ∈ C, evalAtRoot1D c α a = 0 := by
  classical simp [definingSet1D_def]

/-- The defining set $\mathcal{D}_\alpha(f) = \{a \in \mathbb{Z}_r \mid f(\alpha^a) = 0\}$ of a
univariate element $f \in F(r)$. -/
noncomputable def polyDefiningSet1D [NeZero r] (α : L) (f : CyclicGroupAlg F r) :
    Finset (ZMod r) := by
  classical
  exact Finset.univ.filter (fun a : ZMod r ↦ evalAtRoot1D f α a = 0)

/-- Defining equation for `polyDefiningSet1D`. -/
theorem polyDefiningSet1D_def [NeZero r] (α : L) (f : CyclicGroupAlg F r) :
    polyDefiningSet1D α f = by
      classical
      exact Finset.univ.filter (fun a : ZMod r ↦ evalAtRoot1D f α a = 0) := (rfl)

@[simp, grind =]
theorem mem_polyDefiningSet1D_iff [NeZero r] {α : L} {f : CyclicGroupAlg F r} {a : ZMod r} :
    a ∈ polyDefiningSet1D α f ↔ evalAtRoot1D f α a = 0 := by
  classical simp [polyDefiningSet1D_def]

/-- The defining set $\mathcal{D}_{\hat\alpha}(C) = \{(a, b) \in I \mid c(\alpha^a, \beta^b) = 0,\,
\forall c \in C\}$ of a bivariate abelian code $C$ with respect to $\hat\alpha = (\alpha, \beta)$
(Section 2, displayed equation on line 111). -/
noncomputable def definingSet2D [NeZero r₁] [NeZero r₂]
    (αp : L × L) (C : AbelianCode F r₁ r₂) : Finset (ZMod r₁ × ZMod r₂) := by
  classical
  exact Finset.univ.filter (fun p : ZMod r₁ × ZMod r₂ ↦ ∀ c ∈ C, evalAtRoot2D c αp p = 0)

/-- Defining equation for `definingSet2D`. -/
theorem definingSet2D_def [NeZero r₁] [NeZero r₂]
    (αp : L × L) (C : AbelianCode F r₁ r₂) :
    definingSet2D αp C = by
      classical
      exact Finset.univ.filter
        (fun p : ZMod r₁ × ZMod r₂ ↦ ∀ c ∈ C, evalAtRoot2D c αp p = 0) := (rfl)

@[simp, grind =]
theorem mem_definingSet2D_iff [NeZero r₁] [NeZero r₂]
    {αp : L × L} {C : AbelianCode F r₁ r₂} {p : ZMod r₁ × ZMod r₂} :
    p ∈ definingSet2D αp C ↔ ∀ c ∈ C, evalAtRoot2D c αp p = 0 := by
  classical simp [definingSet2D_def]

/-- The defining set $\mathcal{D}_{\hat\alpha}(f) = \{(a, b) \in I \mid f(\alpha^a, \beta^b) = 0\}$
of an element $f \in F(r_1, r_2)$ (Section 2, line 113). -/
noncomputable def polyDefiningSet2D [NeZero r₁] [NeZero r₂]
    (αp : L × L) (f : AbelianGroupAlg F r₁ r₂) : Finset (ZMod r₁ × ZMod r₂) := by
  classical
  exact Finset.univ.filter (fun p : ZMod r₁ × ZMod r₂ ↦ evalAtRoot2D f αp p = 0)

/-- Defining equation for `polyDefiningSet2D`. -/
theorem polyDefiningSet2D_def [NeZero r₁] [NeZero r₂]
    (αp : L × L) (f : AbelianGroupAlg F r₁ r₂) :
    polyDefiningSet2D αp f = by
      classical
      exact Finset.univ.filter
        (fun p : ZMod r₁ × ZMod r₂ ↦ evalAtRoot2D f αp p = 0) := (rfl)

@[simp, grind =]
theorem mem_polyDefiningSet2D_iff [NeZero r₁] [NeZero r₂]
    {αp : L × L} {f : AbelianGroupAlg F r₁ r₂} {p : ZMod r₁ × ZMod r₂} :
    p ∈ polyDefiningSet2D αp f ↔ evalAtRoot2D f αp p = 0 := by
  classical simp [polyDefiningSet2D_def]

end RootsAndDefiningSets

/-! ### $q$-Orbits, Frobenius invariance, and $q$-orbit closure of defining sets -/

section QOrbitsAndFrobenius

variable {r r₁ r₂ : ℕ}

/-- The $q$-cyclotomic coset ($1$-dimensional $q$-orbit) of $a \in \mathbb{Z}_r$ modulo $r$:
$Q(a) = \{\overline{a \cdot q^i} \in \mathbb{Z}_r \mid i \in \mathbb{N}\}$. -/
noncomputable def qOrbit1D [NeZero r] (q : ℕ) (a : ZMod r) : Finset (ZMod r) := by
  classical
  exact Finset.univ.filter (fun x : ZMod r ↦ ∃ i : ℕ, a * (q : ZMod r) ^ i = x)

/-- Defining equation for `qOrbit1D`. -/
theorem qOrbit1D_def [NeZero r] (q : ℕ) (a : ZMod r) :
    qOrbit1D q a = by
      classical
      exact Finset.univ.filter (fun x : ZMod r ↦ ∃ i : ℕ, a * (q : ZMod r) ^ i = x) := (rfl)

@[simp, grind =]
theorem mem_qOrbit1D_iff [NeZero r] {q : ℕ} {a x : ZMod r} :
    x ∈ qOrbit1D q a ↔ ∃ i : ℕ, a * (q : ZMod r) ^ i = x := by
  classical simp [qOrbit1D_def]

theorem self_mem_qOrbit1D [NeZero r] (q : ℕ) (a : ZMod r) :
    a ∈ qOrbit1D q a :=
  mem_qOrbit1D_iff.mpr ⟨0, by simp⟩

/-- The $q$-orbit of $\mathbf{a} = (a, b) \in \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$ modulo
$(r_1, r_2)$ (Section 2, displayed equation on line 116):
$Q(\mathbf{a}) = \{(\overline{a \cdot q^i}, \overline{b \cdot q^i}) \in I \mid i \in \mathbb{N}\}$.
-/
noncomputable def qOrbit2D [NeZero r₁] [NeZero r₂] (q : ℕ) (p : ZMod r₁ × ZMod r₂) :
    Finset (ZMod r₁ × ZMod r₂) := by
  classical
  exact Finset.univ.filter
    (fun x : ZMod r₁ × ZMod r₂ ↦ ∃ i : ℕ, (p.1 * (q : ZMod r₁) ^ i, p.2 * (q : ZMod r₂) ^ i) = x)

/-- Defining equation for `qOrbit2D`. -/
theorem qOrbit2D_def [NeZero r₁] [NeZero r₂] (q : ℕ) (p : ZMod r₁ × ZMod r₂) :
    qOrbit2D q p = by
      classical
      exact Finset.univ.filter (fun x : ZMod r₁ × ZMod r₂ ↦
        ∃ i : ℕ, (p.1 * (q : ZMod r₁) ^ i, p.2 * (q : ZMod r₂) ^ i) = x) := (rfl)

@[simp, grind =]
theorem mem_qOrbit2D_iff [NeZero r₁] [NeZero r₂] {q : ℕ} {p x : ZMod r₁ × ZMod r₂} :
    x ∈ qOrbit2D q p ↔ ∃ i : ℕ, (p.1 * (q : ZMod r₁) ^ i, p.2 * (q : ZMod r₂) ^ i) = x := by
  classical simp [qOrbit2D_def]

theorem self_mem_qOrbit2D [NeZero r₁] [NeZero r₂] (q : ℕ) (p : ZMod r₁ × ZMod r₂) :
    p ∈ qOrbit2D q p :=
  mem_qOrbit2D_iff.mpr ⟨0, by simp⟩

/-- A subset $D \subseteq \mathbb{Z}_r$ is a union of $q$-cyclotomic cosets modulo $r$ if
$Q(a) \subseteq D$ for every $a \in D$. -/
def IsQOrbitClosed1D [NeZero r] (q : ℕ) (D : Finset (ZMod r)) : Prop :=
  ∀ a ∈ D, qOrbit1D q a ⊆ D

/-- Defining equation for `IsQOrbitClosed1D`. -/
theorem isQOrbitClosed1D_def [NeZero r] (q : ℕ) (D : Finset (ZMod r)) :
    IsQOrbitClosed1D q D ↔ ∀ a ∈ D, qOrbit1D q a ⊆ D := Iff.rfl

theorem isQOrbitClosed1D_iff_mul_mem [NeZero r] (q : ℕ) (D : Finset (ZMod r)) :
    IsQOrbitClosed1D q D ↔ ∀ a ∈ D, a * (q : ZMod r) ∈ D := by
  constructor
  · intro hD a ha
    exact hD a ha (mem_qOrbit1D_iff.mpr ⟨1, by simp⟩)
  · intro hmul a ha x hx
    rcases mem_qOrbit1D_iff.mp hx with ⟨i, hi⟩
    rw [← hi]
    clear hx hi
    induction i with
    | zero => simpa using ha
    | succ i ih =>
      rw [pow_succ, ← mul_assoc]
      exact hmul _ ih

/-- The 1D $q$-orbit `qOrbit1D q a` coincides with the canonical cyclotomic coset
`ZMod.cyclotomicCoset r q a`. -/
theorem qOrbit1D_eq_cyclotomicCoset [NeZero r] (q : ℕ) (a : ZMod r) :
    qOrbit1D q a = ZMod.cyclotomicCoset r q a := by
  ext x
  rw [mem_qOrbit1D_iff, ZMod.mem_cyclotomicCoset]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩, fun ⟨i, hi⟩ ↦ ⟨i, hi.symm⟩⟩

/-- Closure under 1D $q$-orbits coincides with closure under `ZMod.cyclotomicCoset`. -/
theorem isQOrbitClosed1D_iff_cyclotomicCoset [NeZero r] (q : ℕ) (D : Finset (ZMod r)) :
    IsQOrbitClosed1D q D ↔ ∀ a ∈ D, ZMod.cyclotomicCoset r q a ⊆ D := by
  simp only [isQOrbitClosed1D_def, qOrbit1D_eq_cyclotomicCoset]

/-- A subset $D \subseteq \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$ is a union of $q$-orbits modulo
$(r_1, r_2)$ if $Q(\mathbf{a}) \subseteq D$ for every $\mathbf{a} \in D$. -/
def IsQOrbitClosed2D [NeZero r₁] [NeZero r₂] (q : ℕ) (D : Finset (ZMod r₁ × ZMod r₂)) : Prop :=
  ∀ p ∈ D, qOrbit2D q p ⊆ D

/-- Defining equation for `IsQOrbitClosed2D`. -/
theorem isQOrbitClosed2D_def [NeZero r₁] [NeZero r₂] (q : ℕ) (D : Finset (ZMod r₁ × ZMod r₂)) :
    IsQOrbitClosed2D q D ↔ ∀ p ∈ D, qOrbit2D q p ⊆ D := Iff.rfl

theorem isQOrbitClosed2D_iff_mul_mem [NeZero r₁] [NeZero r₂] (q : ℕ)
    (D : Finset (ZMod r₁ × ZMod r₂)) :
    IsQOrbitClosed2D q D ↔
      ∀ p ∈ D, (p.1 * (q : ZMod r₁), p.2 * (q : ZMod r₂)) ∈ D := by
  constructor
  · intro hD p hp
    exact hD p hp (mem_qOrbit2D_iff.mpr ⟨1, by simp⟩)
  · intro hmul p hp x hx
    rcases mem_qOrbit2D_iff.mp hx with ⟨i, hi⟩
    rw [← hi]
    clear hx hi
    induction i with
    | zero => simpa using hp
    | succ i ih =>
      rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc]
      exact hmul _ ih

variable {F L : Type*} [Field F] [Fintype F] [Field L] [Algebra F L]

variable (F L) in
/-- The $q$-power Frobenius endomorphism $z \mapsto z^{|F|}$ on any field extension $L$ of a finite
field $F$. -/
def frobeniusCardHom : L →+* L where
  toFun z := z ^ Fintype.card F
  map_zero' := zero_pow Fintype.card_pos.ne'
  map_one' := one_pow _
  map_mul' x y := mul_pow x y _
  map_add' x y := by
    rcases FiniteField.card' F with ⟨p, hcharF, n, hprime, hcard⟩
    have hp : Fact p.Prime := ⟨hprime⟩
    have hcharL : CharP L p := charP_of_injective_algebraMap (algebraMap F L).injective p
    rw [hcard]
    exact add_pow_char_pow x y p n

@[simp]
theorem frobeniusCardHom_apply (z : L) :
    frobeniusCardHom F L z = z ^ Fintype.card F := (rfl)

theorem frobeniusCardHom_algebraMap (c : F) :
    frobeniusCardHom F L (algebraMap F L c) = algebraMap F L c := by
  rw [frobeniusCardHom_apply, ← map_pow, FiniteField.pow_card]

/-- Galois descent for a finite field $F$ inside any extension field $L$: an element $z \in L$
satisfies $z^{|F|} = z$ if and only if $z$ lies in the image of `algebraMap F L`. -/
theorem pow_card_eq_self_iff_mem_range_algebraMap (z : L) :
    z ^ Fintype.card F = z ↔ z ∈ Set.range (algebraMap F L) := by
  classical
  constructor
  · intro hz
    let P : L[X] := X ^ Fintype.card F - X
    have hdeg : P.degree = (Fintype.card F : WithBot ℕ) := by
      dsimp [P]
      rw [degree_sub_eq_left_of_degree_lt]
      · exact degree_X_pow (Fintype.card F)
      · rw [degree_X, degree_X_pow]
        exact WithBot.coe_lt_coe.mpr Fintype.one_lt_card
    have hPne : P ≠ 0 := by
      intro h0
      rw [h0, degree_zero] at hdeg
      exact WithBot.bot_ne_coe hdeg
    have hnat : P.natDegree = Fintype.card F :=
      natDegree_eq_of_degree_eq_some hdeg
    have hsub : Finset.univ.image (algebraMap F L) ⊆ P.roots.toFinset := by
      intro w hw
      rcases Finset.mem_image.mp hw with ⟨c, _, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot.def]
      dsimp [P]
      rw [eval_sub, eval_pow, eval_X, ← map_pow, FiniteField.pow_card, sub_self]
    have hcard_im : (Finset.univ.image (algebraMap F L)).card = Fintype.card F := by
      rw [Finset.card_image_of_injective _ (algebraMap F L).injective, Finset.card_univ]
    have hcard_le : P.roots.toFinset.card ≤ Fintype.card F :=
      (Multiset.toFinset_card_le P.roots).trans (by rw [← hnat]; exact card_roots' P)
    have heq : Finset.univ.image (algebraMap F L) = P.roots.toFinset :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_im]; exact hcard_le)
    have hz_mem : z ∈ P.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot.def]
      dsimp [P]
      rw [eval_sub, eval_pow, eval_X, hz, sub_self]
    rw [← heq, Finset.mem_image] at hz_mem
    rcases hz_mem with ⟨c, _, hcz⟩
    exact ⟨c, hcz⟩
  · rintro ⟨c, rfl⟩
    exact frobeniusCardHom_algebraMap c

theorem evalAtRoot1D_mul_card [NeZero r] {α : L} (hα : α ^ r = 1)
    (f : CyclicGroupAlg F r) (a : ZMod r) :
    evalAtRoot1D f α (a * (Fintype.card F : ZMod r)) =
      (evalAtRoot1D f α a) ^ Fintype.card F := by
  rw [← frobeniusCardHom_apply, evalAtRoot1D_def, evalAtRoot1D_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_mul, frobeniusCardHom_algebraMap, frobeniusCardHom_apply,
    zmodPow_pow_nat hα (i * a) (Fintype.card F), mul_assoc]

theorem evalAtRoot2D_mul_card [NeZero r₁] [NeZero r₂] {αp : L × L}
    (h1 : αp.1 ^ r₁ = 1) (h2 : αp.2 ^ r₂ = 1)
    (f : AbelianGroupAlg F r₁ r₂) (p : ZMod r₁ × ZMod r₂) :
    evalAtRoot2D f αp (p.1 * (Fintype.card F : ZMod r₁), p.2 * (Fintype.card F : ZMod r₂)) =
      (evalAtRoot2D f αp p) ^ Fintype.card F := by
  rw [← frobeniusCardHom_apply, evalAtRoot2D_def, evalAtRoot2D_def, map_sum]
  refine Finset.sum_congr rfl fun ij _ ↦ ?_
  rw [map_mul, map_mul, frobeniusCardHom_algebraMap, frobeniusCardHom_apply,
    frobeniusCardHom_apply, zmodPow_pow_nat h1 (ij.1 * p.1) (Fintype.card F),
    zmodPow_pow_nat h2 (ij.2 * p.2) (Fintype.card F)]
  dsimp only
  simp_rw [mul_assoc]

/-- The defining set $\mathcal{D}_\alpha(f)$ of any univariate polynomial $f \in \mathbb{F}_q(r)$
is a union of $q$-cyclotomic cosets modulo $r$. -/
theorem isQOrbitClosed1D_polyDefiningSet1D [NeZero r] {α : L} (hα : α ^ r = 1)
    (f : CyclicGroupAlg F r) :
    IsQOrbitClosed1D (Fintype.card F) (polyDefiningSet1D α f) := by
  rw [isQOrbitClosed1D_iff_mul_mem]
  intro a ha
  rw [mem_polyDefiningSet1D_iff] at ha ⊢
  rw [evalAtRoot1D_mul_card hα, ha, zero_pow Fintype.card_pos.ne']

/-- The defining set $\mathcal{D}_\alpha(C)$ of any cyclic code $C$ in $\mathbb{F}_q(r)$ is a union
of $q$-cyclotomic cosets modulo $r$. -/
theorem isQOrbitClosed1D_definingSet1D [NeZero r] {α : L} (hα : α ^ r = 1)
    (C : CyclicIdealCode F r) :
    IsQOrbitClosed1D (Fintype.card F) (definingSet1D α C) := by
  rw [isQOrbitClosed1D_iff_mul_mem]
  intro a ha
  rw [mem_definingSet1D_iff] at ha ⊢
  intro c hc
  rw [evalAtRoot1D_mul_card hα, ha c hc, zero_pow Fintype.card_pos.ne']

/-- The defining set $\mathcal{D}_{\hat\alpha}(f)$ of any bivariate polynomial
$f \in \mathbb{F}_q(r_1, r_2)$ is a union of $q$-orbits modulo $(r_1, r_2)$. -/
theorem isQOrbitClosed2D_polyDefiningSet2D [NeZero r₁] [NeZero r₂] {αp : L × L}
    (h1 : αp.1 ^ r₁ = 1) (h2 : αp.2 ^ r₂ = 1) (f : AbelianGroupAlg F r₁ r₂) :
    IsQOrbitClosed2D (Fintype.card F) (polyDefiningSet2D αp f) := by
  rw [isQOrbitClosed2D_iff_mul_mem]
  intro p hp
  rw [mem_polyDefiningSet2D_iff] at hp ⊢
  rw [evalAtRoot2D_mul_card h1 h2, hp, zero_pow Fintype.card_pos.ne']

/-- The defining set $\mathcal{D}_{\hat\alpha}(C)$ of any bivariate abelian code $C$ in
$\mathbb{F}_q(r_1, r_2)$ is a union of $q$-orbits modulo $(r_1, r_2)$ (Section 2, line 117). -/
theorem isQOrbitClosed2D_definingSet2D [NeZero r₁] [NeZero r₂] {αp : L × L}
    (h1 : αp.1 ^ r₁ = 1) (h2 : αp.2 ^ r₂ = 1) (C : AbelianCode F r₁ r₂) :
    IsQOrbitClosed2D (Fintype.card F) (definingSet2D αp C) := by
  rw [isQOrbitClosed2D_iff_mul_mem]
  intro p hp
  rw [mem_definingSet2D_iff] at hp ⊢
  intro c hc
  rw [evalAtRoot2D_mul_card h1 h2, hp c hc, zero_pow Fintype.card_pos.ne']

/-- Right-multiplication by $|F|$ on `ZMod r` as a permutation when $\gcd(r, |F|) = 1$. -/
def mulCardEquiv1D (hcop : Nat.Coprime r (Fintype.card F)) :
    ZMod r ≃ ZMod r :=
  (ZMod.unitOfCoprime (Fintype.card F) hcop.symm).mulRight

omit [Field F] in
@[simp]
theorem mulCardEquiv1D_apply (hcop : Nat.Coprime r (Fintype.card F)) (a : ZMod r) :
    mulCardEquiv1D hcop a = a * (Fintype.card F : ZMod r) := by
  change a * ((ZMod.unitOfCoprime (Fintype.card F) hcop.symm : (ZMod r)ˣ) : ZMod r) = _
  rw [ZMod.coe_unitOfCoprime]

omit [Field F] in
/-- If $D \subseteq \mathbb{Z}_r$ is closed under multiplication by $q = |F|$ and $\gcd(r, q) = 1$,
then $a \cdot q \in D \iff a \in D$, and hence the complement $D^c$ is also $q$-orbit closed. -/
theorem mul_card_mem_iff_of_isQOrbitClosed1D [NeZero r]
    (hcop : Nat.Coprime r (Fintype.card F)) {D : Finset (ZMod r)}
    (hD : IsQOrbitClosed1D (Fintype.card F) D) (a : ZMod r) :
    a * (Fintype.card F : ZMod r) ∈ D ↔ a ∈ D := by
  let u : (ZMod r)ˣ := ZMod.unitOfCoprime (Fintype.card F) hcop.symm
  have hu_coe : (u : ZMod r) = (Fintype.card F : ZMod r) := ZMod.coe_unitOfCoprime _ _
  have hmul := (isQOrbitClosed1D_iff_mul_mem (Fintype.card F) D).mp hD
  refine ⟨fun haq ↦ ?_, fun ha ↦ hmul a ha⟩
  have hpow : ∀ k : ℕ, (a * (u : ZMod r)) * (u : ZMod r) ^ k ∈ D := fun k ↦ by
    induction k with
    | zero => simpa [hu_coe] using haq
    | succ k ih => rw [pow_succ, ← mul_assoc, hu_coe]; exact hmul _ ih
  have horder_pos : 0 < orderOf u := (isOfFinOrder_of_finite u).orderOf_pos
  have hspec := hpow (orderOf u - 1)
  rwa [mul_assoc, ← pow_succ', Nat.sub_add_cancel horder_pos, ← Units.val_pow_eq_pow_val,
    orderOf_dvd_iff_pow_eq_one.mp dvd_rfl, Units.val_one, mul_one] at hspec

omit [Field F] in
theorem isQOrbitClosed1D_compl [NeZero r] (hcop : Nat.Coprime r (Fintype.card F))
    {D : Finset (ZMod r)} (hD : IsQOrbitClosed1D (Fintype.card F) D) :
    IsQOrbitClosed1D (Fintype.card F) Dᶜ := by
  rw [isQOrbitClosed1D_iff_mul_mem]
  intro a ha
  rw [Finset.mem_compl] at ha ⊢
  rwa [mul_card_mem_iff_of_isQOrbitClosed1D hcop hD]

omit [Field F] in
/-- If $D \subseteq \mathbb{Z}_{r_1} \times \mathbb{Z}_{r_2}$ is $q$-orbit closed and
$\gcd(r_1, q) = \gcd(r_2, q) = 1$, then $(a q, b q) \in D \iff (a, b) \in D$, and hence $D^c$ is
also $q$-orbit closed. -/
theorem mul_card_mem_iff_of_isQOrbitClosed2D [NeZero r₁] [NeZero r₂]
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F))
    {D : Finset (ZMod r₁ × ZMod r₂)} (hD : IsQOrbitClosed2D (Fintype.card F) D)
    (p : ZMod r₁ × ZMod r₂) :
    (p.1 * (Fintype.card F : ZMod r₁), p.2 * (Fintype.card F : ZMod r₂)) ∈ D ↔ p ∈ D := by
  let u₁ : (ZMod r₁)ˣ := ZMod.unitOfCoprime (Fintype.card F) hcop₁.symm
  let u₂ : (ZMod r₂)ˣ := ZMod.unitOfCoprime (Fintype.card F) hcop₂.symm
  have hu₁_coe : (u₁ : ZMod r₁) = (Fintype.card F : ZMod r₁) := ZMod.coe_unitOfCoprime _ _
  have hu₂_coe : (u₂ : ZMod r₂) = (Fintype.card F : ZMod r₂) := ZMod.coe_unitOfCoprime _ _
  have hmul := (isQOrbitClosed2D_iff_mul_mem (Fintype.card F) D).mp hD
  refine ⟨fun hpq ↦ ?_, fun hp ↦ hmul p hp⟩
  have hpow : ∀ k : ℕ,
      ((p.1 * (u₁ : ZMod r₁)) * (u₁ : ZMod r₁) ^ k,
        (p.2 * (u₂ : ZMod r₂)) * (u₂ : ZMod r₂) ^ k) ∈ D := fun k ↦ by
    induction k with
    | zero => simpa [hu₁_coe, hu₂_coe] using hpq
    | succ k ih =>
      rw [pow_succ, pow_succ, ← mul_assoc, ← mul_assoc, hu₁_coe, hu₂_coe]
      exact hmul _ ih
  have hN_pos : 0 < orderOf u₁ * orderOf u₂ :=
    Nat.mul_pos (isOfFinOrder_of_finite u₁).orderOf_pos (isOfFinOrder_of_finite u₂).orderOf_pos
  have hu1 : (u₁ : ZMod r₁) ^ (orderOf u₁ * orderOf u₂) = 1 := by
    rw [← Units.val_pow_eq_pow_val, pow_mul, orderOf_dvd_iff_pow_eq_one.mp dvd_rfl, one_pow,
      Units.val_one]
  have hu2 : (u₂ : ZMod r₂) ^ (orderOf u₁ * orderOf u₂) = 1 := by
    rw [← Units.val_pow_eq_pow_val, mul_comm, pow_mul, orderOf_dvd_iff_pow_eq_one.mp dvd_rfl,
      one_pow, Units.val_one]
  have hspec := hpow (orderOf u₁ * orderOf u₂ - 1)
  rwa [mul_assoc, mul_assoc, ← pow_succ', ← pow_succ', Nat.sub_add_cancel hN_pos,
    hu1, hu2, mul_one, mul_one] at hspec

omit [Field F] in
theorem isQOrbitClosed2D_compl [NeZero r₁] [NeZero r₂]
    (hcop₁ : Nat.Coprime r₁ (Fintype.card F)) (hcop₂ : Nat.Coprime r₂ (Fintype.card F))
    {D : Finset (ZMod r₁ × ZMod r₂)} (hD : IsQOrbitClosed2D (Fintype.card F) D) :
    IsQOrbitClosed2D (Fintype.card F) Dᶜ := by
  rw [isQOrbitClosed2D_iff_mul_mem]
  intro p hp
  rw [Finset.mem_compl] at hp ⊢
  rwa [mul_card_mem_iff_of_isQOrbitClosed2D hcop₁ hcop₂ hD]

end QOrbitsAndFrobenius

section FiniteFieldRoots

/-- Any finite field `K` contains a primitive `k`-th root of unity whenever `k ≠ 0` divides
`Nat.card K - 1`. -/
theorem exists_isPrimitiveRoot_of_dvd_card_sub_one (K : Type*) [Field K] [Finite K]
    {k : ℕ} (hk0 : k ≠ 0) (hdvd : k ∣ Nat.card K - 1) :
    ∃ α : K, IsPrimitiveRoot α k := by
  classical
  have : Fintype K := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hprim_g : IsPrimitiveRoot (g : K) (Fintype.card K - 1) := by
    rw [IsPrimitiveRoot.iff_orderOf, orderOf_units, orderOf_eq_card_of_forall_mem_zpowers hg,
      Nat.card_eq_fintype_card, Fintype.card_units]
  rcases hdvd with ⟨d, hd⟩
  have hd0 : d ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hd
    have := Fintype.one_lt_card (α := K)
    omega
  rw [hd] at hprim_g
  exact ⟨(g : K) ^ d, hprim_g.pow
    (Nat.mul_pos (Nat.pos_of_ne_zero hk0) (Nat.pos_of_ne_zero hd0)) (mul_comm k d)⟩

end FiniteFieldRoots

end Papers.arxiv_2402_04295
