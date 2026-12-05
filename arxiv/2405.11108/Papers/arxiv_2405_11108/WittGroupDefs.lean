module

public import PaperLib.Algebra.TransposedPoisson.Basic
public import PaperLib.Algebra.TransposedPoisson.LieStructure
public import Mathlib.Algebra.Lie.Graded
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Analysis.Complex.Basic

/-!
# Generalized Not-Finitely Graded Witt Algebras $W_n(G, F)$ and $W_n(G)$

Constructs the Witt-type Lie algebras `WittAlgebra G F f₀` (`W_n(G, F)`) and `WittGroup G n`
(`W_n(G)`) for an additive subgroup `G : AddSubgroup ℂ` and additive submonoid `F : AddSubmonoid ℂ`
via the Wronskian bracket `LinearMap.wronskianBracket` of the derivation `wittDeriv G F f₀` on
`AddMonoidAlgebra ℂ (G × F)`, together with its canonical `G`-grading and associative algebra
mutations.

## Main declarations

- `Papers.arxiv_2405_11108.wittDeriv`: derivation `x^g y^f ↦ g x^g y^f + f x^g y^{f+f₀}` on
  `AddMonoidAlgebra ℂ (G × F)`.
- `Papers.arxiv_2405_11108.WittAlgebra`, `WittAlgebra.L`, `WittAlgebra.basis`,
  `WittAlgebra.lie_L`, `WittAlgebra.grading`, `WittAlgebra.instGradedLieAlgebra`.
- `Papers.arxiv_2405_11108.WittAlgebra.mutationMul`,
  `WittAlgebra.isTransposedPoissonMul_mutationMul`.
- `Papers.arxiv_2405_11108.intSubmonoid`, `Papers.arxiv_2405_11108.WittGroup`,
  `WittGroup.L`, `WittGroup.lie_L`.

## Source correspondence

From `main.tex` (`\section{... W_n(G)}`,
Remark `\label{ab1}`):
- `main.tex:879-885`: `WittGroup`, `WittGroup.L`, `WittGroup.lie_L`.
- `main.tex:984` & `1023`: `AddMonoidAlgebra ℂ (G × F)`, `WittAlgebra.mutationMul`.
- `main.tex:1036-1043`: `WittAlgebra`, `WittAlgebra.L`, `WittAlgebra.lie_L`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_11108

open scoped DirectSum

section WittDeriv

variable (G : AddSubgroup ℂ) (F : AddSubmonoid ℂ) (f₀ : F)

/-- Canonical `ℂ`-derivation on `AddMonoidAlgebra ℂ (G × F)` sending the basis element
`single (g, f) 1` to `g • single (g, f) 1 + f • single (g, f + f₀) 1`. -/
noncomputable def wittDeriv :
    AddMonoidAlgebra ℂ (G × F) →ₗ[ℂ] AddMonoidAlgebra ℂ (G × F) :=
  (AddMonoidAlgebra.basis (G × F) ℂ).constr ℂ fun p ↦
    (p.1 : ℂ) • AddMonoidAlgebra.single p 1 +
      (p.2 : ℂ) • AddMonoidAlgebra.single (p.1, p.2 + f₀) 1

/-- Evaluation of `wittDeriv` on a single monomial `AddMonoidAlgebra.single (g, f) 1`. -/
theorem wittDeriv_single (g : G) (f : F) :
    wittDeriv G F f₀ (AddMonoidAlgebra.single (g, f) 1) =
      (g : ℂ) • AddMonoidAlgebra.single (g, f) 1 +
        (f : ℂ) • AddMonoidAlgebra.single (g, f + f₀) 1 := by
  conv_lhs => rw [wittDeriv, ← AddMonoidAlgebra.basis_apply, Module.Basis.constr_basis]

/-- `wittDeriv G F f₀` is a multiplicative derivation on `AddMonoidAlgebra ℂ (G × F)`. -/
theorem isMulDerivation_wittDeriv :
    (wittDeriv G F f₀).IsMulDerivation := by
  rw [LinearMap.isMulDerivation_iff]
  intro x y
  induction x using AddMonoidAlgebra.induction_on with
  | of p =>
    induction y using AddMonoidAlgebra.induction_on with
    | of q =>
      rcases p with ⟨g₁, f₁⟩
      rcases q with ⟨g₂, f₂⟩
      simp only [AddMonoidAlgebra.of_apply, toAdd_ofAdd, AddMonoidAlgebra.single_mul_single,
        one_mul]
      simp only [Prod.mk_add_mk, wittDeriv_single, mul_add, mul_smul_comm,
        AddMonoidAlgebra.single_mul_single, mul_one, AddSubgroup.coe_add,
        AddSubmonoid.coe_add, add_smul]
      have ha1 : f₁ + (f₂ + f₀) = f₁ + f₂ + f₀ := (add_assoc f₁ f₂ f₀).symm
      have ha2 : f₂ + (f₁ + f₀) = f₁ + f₂ + f₀ := by
        rw [add_left_comm f₂ f₁ f₀, add_assoc]
      rw [ha1, ha2]
      abel
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [mul_add, add_mul, map_add, hy₁, hy₂]
      abel
    | smul r y hy =>
      simp only [mul_smul_comm, smul_mul_assoc, map_smul, hy, smul_add]
  | add x₁ x₂ hx₁ hx₂ =>
    simp only [add_mul, mul_add, map_add, hx₁, hx₂]
    abel
  | smul r x hx =>
    simp only [smul_mul_assoc, mul_smul_comm, map_smul, hx, smul_add]

end WittDeriv

/-- The generalized not-finitely graded Witt-type Lie algebra `W_{f₀}(G, F)` over `ℂ`, realized
on the vector space of `AddMonoidAlgebra ℂ (G × F)` with the Wronskian bracket of `wittDeriv`. -/
@[ext]
structure WittAlgebra (G : AddSubgroup ℂ) (F : AddSubmonoid ℂ) (f₀ : F) where
  /-- Underlying element in the commutative group/monoid algebra `ℂ[G × F]`. -/
  val : AddMonoidAlgebra ℂ (G × F)

namespace WittAlgebra

section LinearStructure

variable {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ} {f₀ : F}

/-- Componentwise additive commutative group structure on `WittAlgebra G F f₀`. -/
noncomputable instance instAddCommGroup : AddCommGroup (WittAlgebra G F f₀) where
  zero := ⟨0⟩
  add x y := ⟨x.val + y.val⟩
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  nsmul n x := ⟨n • x.val⟩
  zsmul z x := ⟨z • x.val⟩
  add_assoc _ _ _ := WittAlgebra.ext (add_assoc _ _ _)
  zero_add _ := WittAlgebra.ext (zero_add _)
  add_zero _ := WittAlgebra.ext (add_zero _)
  nsmul_zero x := WittAlgebra.ext (zero_nsmul x.val)
  nsmul_succ n x := WittAlgebra.ext (succ_nsmul x.val n)
  zsmul_zero' x := WittAlgebra.ext (zero_zsmul x.val)
  zsmul_succ' n x := WittAlgebra.ext (SubNegMonoid.zsmul_succ' n x.val)
  zsmul_neg' n x := WittAlgebra.ext (SubNegMonoid.zsmul_neg' n x.val)
  neg_add_cancel _ := WittAlgebra.ext (neg_add_cancel _)
  add_comm _ _ := WittAlgebra.ext (add_comm _ _)
  sub_eq_add_neg _ _ := WittAlgebra.ext (sub_eq_add_neg _ _)

/-- Inhabited instance on `WittAlgebra G F f₀`. -/
noncomputable instance instInhabited : Inhabited (WittAlgebra G F f₀) := ⟨0⟩

/-- Componentwise `ℂ`-module structure on `WittAlgebra G F f₀`. -/
noncomputable instance instModule : Module ℂ (WittAlgebra G F f₀) where
  smul r x := ⟨r • x.val⟩
  one_smul _ := WittAlgebra.ext (one_smul _ _)
  mul_smul _ _ _ := WittAlgebra.ext (mul_smul _ _ _)
  smul_zero _ := WittAlgebra.ext (smul_zero _)
  smul_add _ _ _ := WittAlgebra.ext (smul_add _ _ _)
  add_smul _ _ _ := WittAlgebra.ext (add_smul _ _ _)
  zero_smul x := WittAlgebra.ext (zero_smul ℂ x.val)

@[simp] theorem zero_val : (0 : WittAlgebra G F f₀).val = 0 := rfl
@[simp] theorem add_val (x y : WittAlgebra G F f₀) : (x + y).val = x.val + y.val := rfl
@[simp] theorem neg_val (x : WittAlgebra G F f₀) : (-x).val = -x.val := rfl
@[simp] theorem sub_val (x y : WittAlgebra G F f₀) : (x - y).val = x.val - y.val := rfl
@[simp] theorem smul_val (r : ℂ) (x : WittAlgebra G F f₀) : (r • x).val = r • x.val := rfl
@[simp] theorem nsmul_val (n : ℕ) (x : WittAlgebra G F f₀) : (n • x).val = n • x.val := rfl
@[simp] theorem zsmul_val (z : ℤ) (x : WittAlgebra G F f₀) : (z • x).val = z • x.val := rfl

variable (G F f₀)

/-- Canonical `ℂ`-linear equivalence `AddMonoidAlgebra ℂ (G × F) ≃ₗ[ℂ] WittAlgebra G F f₀`. -/
@[expose] noncomputable def ofAlgebra :
    AddMonoidAlgebra ℂ (G × F) ≃ₗ[ℂ] WittAlgebra G F f₀ where
  toFun v := ⟨v⟩
  invFun x := x.val
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem ofAlgebra_apply (v : AddMonoidAlgebra ℂ (G × F)) :
    (ofAlgebra G F f₀ v).val = v := rfl

@[simp]
theorem ofAlgebra_symm_apply (x : WittAlgebra G F f₀) :
    (ofAlgebra G F f₀).symm x = x.val := rfl

/-- Basis vector `L_{g, f}` of `WittAlgebra G F f₀`. -/
@[expose] noncomputable def L (g : G) (f : F) : WittAlgebra G F f₀ :=
  ⟨AddMonoidAlgebra.single (g, f) 1⟩

/-- Definitional formula for `WittAlgebra.L`. -/
theorem L_def (g : G) (f : F) :
    L G F f₀ g f = ⟨AddMonoidAlgebra.single (g, f) 1⟩ := rfl

@[simp]
theorem L_val (g : G) (f : F) :
    (L G F f₀ g f).val = AddMonoidAlgebra.single (g, f) 1 := rfl

/-- Canonical `(G × F)`-indexed `ℂ`-basis of `WittAlgebra G F f₀`. -/
noncomputable def basis : Module.Basis (G × F) ℂ (WittAlgebra G F f₀) :=
  (AddMonoidAlgebra.basis (G × F) ℂ).map (ofAlgebra G F f₀)

@[simp]
theorem basis_apply (p : G × F) : basis G F f₀ p = L G F f₀ p.1 p.2 := by
  apply WittAlgebra.ext
  simp only [basis, Module.Basis.map_apply, AddMonoidAlgebra.basis_apply, ofAlgebra_apply, L_val]

@[simp]
theorem basis_repr_apply (x : WittAlgebra G F f₀) (p : G × F) :
    (basis G F f₀).repr x p = x.val.coeff p := by
  simp [basis, AddMonoidAlgebra.basis, AddMonoidAlgebra.coeffLinearEquiv_apply]

/-- Every basis element `L G F f₀ g f` is nonzero. -/
theorem L_ne_zero (g : G) (f : F) : L G F f₀ g f ≠ 0 := by
  intro h
  have hc := congrArg (fun x : WittAlgebra G F f₀ ↦ x.val.coeff (g, f)) h
  simp at hc

/-- Two `ℂ`-linear maps out of `WittAlgebra G F f₀` agree iff they agree on every `L G F f₀ g f`. -/
theorem linearMap_ext {M : Type*} [AddCommMonoid M] [Module ℂ M]
    {φ ψ : WittAlgebra G F f₀ →ₗ[ℂ] M}
    (h : ∀ (g : G) (f : F), φ (L G F f₀ g f) = ψ (L G F f₀ g f)) : φ = ψ := by
  apply (basis G F f₀).ext
  rintro ⟨g, f⟩
  simpa [basis_apply] using h g f

end LinearStructure

section LieStructure

variable {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ} {f₀ : F}

/-- Lie bracket on `WittAlgebra G F f₀`, defined via `LinearMap.wronskianBracket` of
`wittDeriv G F f₀`. -/
noncomputable instance instBracket : Bracket (WittAlgebra G F f₀) (WittAlgebra G F f₀) where
  bracket x y := ⟨LinearMap.wronskianBracket (wittDeriv G F f₀) x.val y.val⟩

@[simp]
theorem lie_val (x y : WittAlgebra G F f₀) :
    (⁅x, y⁆).val = LinearMap.wronskianBracket (wittDeriv G F f₀) x.val y.val := rfl

/-- `LieRing` instance on `WittAlgebra G F f₀`, inherited from `wronskianBracket`. -/
noncomputable instance instLieRing : LieRing (WittAlgebra G F f₀) :=
  have htp := (isMulDerivation_wittDeriv G F f₀).isTransposedPoissonBracket_wronskianBracket
  { add_lie := fun _ _ _ ↦ WittAlgebra.ext (by
      simp only [add_val, lie_val, map_add, LinearMap.add_apply])
    lie_add := fun _ _ _ ↦ WittAlgebra.ext (by
      simp only [add_val, lie_val, map_add])
    lie_self := fun x ↦ WittAlgebra.ext (htp.apply_self x.val)
    leibniz_lie := fun x y z ↦ by
      apply WittAlgebra.ext
      have hjac := htp.jacobi x.val y.val z.val
      have hskew : ∀ a b : AddMonoidAlgebra ℂ (G × F),
          LinearMap.wronskianBracket (wittDeriv G F f₀) a b =
            -LinearMap.wronskianBracket (wittDeriv G F f₀) b a := htp.skew
      simp only [add_val, lie_val]
      rw [hskew z.val x.val, map_neg,
        hskew z.val (LinearMap.wronskianBracket (wittDeriv G F f₀) x.val y.val)] at hjac
      rw [← sub_eq_zero, ← hjac]
      abel }

/-- `LieAlgebra ℂ` instance on `WittAlgebra G F f₀`. -/
noncomputable instance instLieAlgebra : LieAlgebra ℂ (WittAlgebra G F f₀) where
  lie_smul r x y := WittAlgebra.ext (by
    simp only [smul_val, lie_val, map_smul])

/-- Bracket of two basis elements `L g₁ f₁` and `L g₂ f₂` in `WittAlgebra G F f₀`. -/
@[simp]
theorem lie_L (g₁ g₂ : G) (f₁ f₂ : F) :
    ⁅L G F f₀ g₁ f₁, L G F f₀ g₂ f₂⁆ =
      ((g₂ : ℂ) - g₁) • L G F f₀ (g₁ + g₂) (f₁ + f₂) +
        ((f₂ : ℂ) - f₁) • L G F f₀ (g₁ + g₂) (f₁ + f₂ + f₀) := by
  apply WittAlgebra.ext
  simp only [lie_val, L_val, LinearMap.wronskianBracket_apply, wittDeriv_single,
    mul_add, mul_smul_comm, AddMonoidAlgebra.single_mul_single, one_mul, Prod.mk_add_mk,
    add_val, smul_val]
  rw [add_comm g₂ g₁, add_comm f₂ f₁]
  simp only [sub_smul]
  abel

end LieStructure

section Grading

variable (G : AddSubgroup ℂ) (F : AddSubmonoid ℂ) (f₀ : F)

/-- Degree-`d` homogeneous subspace `W_{f₀}(G, F)_d = {x | ∀ g f, g ≠ d → coeff x (g, f) = 0}`
for `d : G`. -/
noncomputable def grading (d : G) : Submodule ℂ (WittAlgebra G F f₀) where
  carrier := {x | ∀ (g : G) (f : F), g ≠ d → x.val.coeff (g, f) = 0}
  zero_mem' _ _ _ := rfl
  add_mem' hx hy g f hg := by simp [hx g f hg, hy g f hg]
  smul_mem' r _ hx g f hg := by simp [hx g f hg]

@[simp]
theorem mem_grading_iff {d : G} {x : WittAlgebra G F f₀} :
    x ∈ grading G F f₀ d ↔ ∀ (g : G) (f : F), g ≠ d → x.val.coeff (g, f) = 0 := Iff.rfl

theorem L_mem_grading (d : G) (f : F) :
    L G F f₀ d f ∈ grading G F f₀ d := by
  intro g k hgd
  simp [L_val, AddMonoidAlgebra.coeff_single, hgd]

private lemma eq_coeff_sum_L {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ} {f₀ : F}
    (x : WittAlgebra G F f₀) :
    x = x.val.coeff.sum fun p c ↦ c • L G F f₀ p.1 p.2 := by
  apply WittAlgebra.ext
  apply AddMonoidAlgebra.coeff_inj.mp
  rw [Finsupp.sum]
  conv_lhs => rw [← Finsupp.sum_single x.val.coeff, Finsupp.sum]
  symm
  induction x.val.coeff.support using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_val, AddMonoidAlgebra.coeff_add, ih]
    congr 1; ext q; simp [L_val]

private lemma directSum_of_eq_of_eq {G : Type*} {L : Type*} [DecidableEq G]
    [AddCommGroup L] [Module ℂ L]
    (ℒ : G → Submodule ℂ L) {d₁ d₂ : G} (hd : d₁ = d₂) {x : L}
    (hx₁ : x ∈ ℒ d₁) (hx₂ : x ∈ ℒ d₂) :
    DirectSum.of (fun d ↦ ℒ d) d₁ ⟨x, hx₁⟩ = DirectSum.of (fun d ↦ ℒ d) d₂ ⟨x, hx₂⟩ := by
  subst hd; rfl

/-- `WittAlgebra G F f₀` is `G`-graded as a Lie algebra. -/
noncomputable instance instGradedLieAlgebra : GradedLieAlgebra (grading G F f₀) where
  decompose' x :=
    x.val.coeff.sum fun p c ↦
      DirectSum.of (fun d ↦ grading G F f₀ d) p.1
        ⟨c • L G F f₀ p.1 p.2, (grading G F f₀ p.1).smul_mem c (L_mem_grading G F f₀ p.1 p.2)⟩
  left_inv x := by
    dsimp only
    rw [map_finsuppSum]
    simp only [DirectSum.coeAddMonoidHom_of]
    exact (eq_coeff_sum_L x).symm
  right_inv d := by
    induction d using DirectSum.induction_on with
    | zero =>
      dsimp only
      rw [map_zero, zero_val, AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]
    | @of g x =>
      obtain ⟨xv, hx⟩ := x
      dsimp only
      rw [DirectSum.coeAddMonoidHom_of]
      have hsupp : ∀ p ∈ xv.val.coeff.support, p.1 = g := by
        intro ⟨p₁, p₂⟩ hp
        by_contra hne
        exact Finsupp.mem_support_iff.mp hp (hx p₁ p₂ hne)
      have hmem_s : ∀ s : Finset (G × F), (∀ p ∈ s, p.1 = g) →
          (∑ p ∈ s, xv.val.coeff p • L G F f₀ p.1 p.2) ∈ grading G F f₀ g := fun s hs ↦
        Submodule.sum_mem _ fun p hp ↦ by
          rw [hs p hp]; exact (grading G F f₀ g).smul_mem _ (L_mem_grading G F f₀ g p.2)
      have hsum_s : ∀ (s : Finset (G × F)) (hs : ∀ p ∈ s, p.1 = g),
          ∑ p ∈ s, DirectSum.of (fun d ↦ grading G F f₀ d) p.1
            ⟨xv.val.coeff p • L G F f₀ p.1 p.2,
              (grading G F f₀ p.1).smul_mem _ (L_mem_grading G F f₀ p.1 p.2)⟩ =
          DirectSum.of (fun d ↦ grading G F f₀ d) g
            ⟨∑ p ∈ s, xv.val.coeff p • L G F f₀ p.1 p.2, hmem_s s hs⟩ := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          intro _
          simp only [Finset.sum_empty]
          have hz : (⟨(0 : WittAlgebra G F f₀), hmem_s ∅ (by simp)⟩ : grading G F f₀ g) = 0 :=
            Subtype.ext rfl
          rw [hz, map_zero]
        | insert a s ha ih =>
          intro hs
          rw [Finset.sum_insert ha, ih fun p hp ↦ hs p (Finset.mem_insert_of_mem hp)]
          have ha1 : a.1 = g := hs a (Finset.mem_insert_self a s)
          have ha_mem : xv.val.coeff a • L G F f₀ a.1 a.2 ∈ grading G F f₀ g := by
            rw [ha1]; exact (grading G F f₀ g).smul_mem _ (L_mem_grading G F f₀ g a.2)
          rw [directSum_of_eq_of_eq (grading G F f₀) ha1 _ ha_mem, ← map_add]
          congr 1; apply Subtype.ext
          rw [Submodule.coe_add]; exact (Finset.sum_insert ha).symm
      rw [Finsupp.sum, hsum_s xv.val.coeff.support hsupp]
      congr 1
      apply Subtype.ext
      have hsumL : (∑ p ∈ xv.val.coeff.support, xv.val.coeff p • L G F f₀ p.1 p.2) = xv := by
        change (xv.val.coeff.sum fun p c ↦ c • L G F f₀ p.1 p.2) = xv
        exact (eq_coeff_sum_L xv).symm
      exact hsumL
    | add a b ha hb =>
      have ha' := ha
      have hb' := hb
      dsimp only at ha' hb' ⊢
      have hlin : ∀ u v : WittAlgebra G F f₀,
          (u + v).val.coeff.sum (fun p c ↦
            DirectSum.of (fun d ↦ grading G F f₀ d) p.1
              ⟨c • L G F f₀ p.1 p.2,
                (grading G F f₀ p.1).smul_mem c (L_mem_grading G F f₀ p.1 p.2)⟩) =
          u.val.coeff.sum (fun p c ↦
            DirectSum.of (fun d ↦ grading G F f₀ d) p.1
              ⟨c • L G F f₀ p.1 p.2,
                (grading G F f₀ p.1).smul_mem c (L_mem_grading G F f₀ p.1 p.2)⟩) +
          v.val.coeff.sum (fun p c ↦
            DirectSum.of (fun d ↦ grading G F f₀ d) p.1
              ⟨c • L G F f₀ p.1 p.2,
                (grading G F f₀ p.1).smul_mem c (L_mem_grading G F f₀ p.1 p.2)⟩) := by
        intro u v
        refine Finsupp.sum_add_index' (fun p ↦ ?_) (fun p c₁ c₂ ↦ ?_)
        · have hz : (⟨(0 : ℂ) • L G F f₀ p.1 p.2,
              (grading G F f₀ p.1).smul_mem 0 (L_mem_grading G F f₀ p.1 p.2)⟩ :
              grading G F f₀ p.1) = 0 := Subtype.ext (zero_smul ℂ _)
          rw [hz, map_zero]
        · rw [← map_add]; congr 1; apply Subtype.ext
          rw [Submodule.coe_add]; exact add_smul c₁ c₂ _
      rw [map_add, hlin, ha', hb']
  bracket_mem {d₁ d₂} x y hx hy := by
    rw [vadd_eq_add]
    have hmem : ∀ a : WittAlgebra G F f₀, a ∈ grading G F f₀ d₁ →
        ∀ b : WittAlgebra G F f₀, b ∈ grading G F f₀ d₂ →
          ⁅a, b⁆ ∈ grading G F f₀ (d₁ + d₂) := by
      intro a ha b hb
      rw [eq_coeff_sum_L a, eq_coeff_sum_L b, Finsupp.sum, Finsupp.sum, sum_lie]
      refine Submodule.sum_mem _ fun p₁ hp₁ ↦ ?_
      rw [lie_sum]
      refine Submodule.sum_mem _ fun p₂ hp₂ ↦ ?_
      have hp1 : p₁.1 = d₁ := by
        by_contra hc
        exact Finsupp.mem_support_iff.mp hp₁ (ha p₁.1 p₁.2 hc)
      have hp2 : p₂.1 = d₂ := by
        by_contra hc
        exact Finsupp.mem_support_iff.mp hp₂ (hb p₂.1 p₂.2 hc)
      rw [smul_lie, lie_smul, lie_L, hp1, hp2]
      exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
        (Submodule.add_mem _ (Submodule.smul_mem _ _ (L_mem_grading G F f₀ (d₁ + d₂) _))
          (Submodule.smul_mem _ _ (L_mem_grading G F f₀ (d₁ + d₂) _))))
    exact hmem x hx y hy

end Grading

section Mutation

variable {G : AddSubgroup ℂ} {F : AddSubmonoid ℂ} {f₀ : F}

/-- Mutation multiplication `x ·_w y = x * w * y` on `WittAlgebra G F f₀` induced by `w` in the
commutative associative monoid algebra `AddMonoidAlgebra ℂ (G × F)`. -/
@[expose] noncomputable def mutationMul (w : AddMonoidAlgebra ℂ (G × F)) :
    WittAlgebra G F f₀ →ₗ[ℂ] WittAlgebra G F f₀ →ₗ[ℂ] WittAlgebra G F f₀ :=
  LinearMap.mk₂ ℂ (fun x y ↦ ⟨x.val * w * y.val⟩)
    (fun _ _ _ ↦ WittAlgebra.ext (by simp [add_mul]))
    (fun _ _ _ ↦ WittAlgebra.ext (by simp))
    (fun _ _ _ ↦ WittAlgebra.ext (by simp [mul_add]))
    (fun _ _ _ ↦ WittAlgebra.ext (by simp))

@[simp]
theorem mutationMul_apply (w : AddMonoidAlgebra ℂ (G × F)) (x y : WittAlgebra G F f₀) :
    mutationMul w x y = ⟨x.val * w * y.val⟩ := rfl

/-- Every mutation of `AddMonoidAlgebra ℂ (G × F)` yields a transposed Poisson multiplication on
`WittAlgebra G F f₀`. -/
theorem isTransposedPoissonMul_mutationMul (w : AddMonoidAlgebra ℂ (G × F)) :
    LieAlgebra.IsTransposedPoissonMul (mutationMul (G := G) (F := F) (f₀ := f₀) w) := by
  refine ⟨fun x y ↦ WittAlgebra.ext ?_, fun x y z ↦ WittAlgebra.ext ?_,
    fun x y z ↦ WittAlgebra.ext ?_⟩
  · simp only [mutationMul_apply]; ring
  · simp only [mutationMul_apply]; ring
  · simp only [two_nsmul, add_val, lie_val, mutationMul_apply, LinearMap.wronskianBracket_apply]
    have hD := isMulDerivation_wittDeriv G F f₀
    have hzx : wittDeriv G F f₀ (z.val * w * x.val) =
        z.val * w * wittDeriv G F f₀ x.val + wittDeriv G F f₀ (z.val * w) * x.val := by
      simpa only [smul_eq_mul, add_comm, mul_comm x.val] using hD (z.val * w) x.val
    have hzy : wittDeriv G F f₀ (z.val * w * y.val) =
        z.val * w * wittDeriv G F f₀ y.val + wittDeriv G F f₀ (z.val * w) * y.val := by
      simpa only [smul_eq_mul, add_comm, mul_comm y.val] using hD (z.val * w) y.val
    rw [hzx, hzy]
    ring

end Mutation

end WittAlgebra

/-- The additive submonoid `ℤ` inside `ℂ`. -/
@[expose] def intSubmonoid : AddSubmonoid ℂ :=
  (Int.castAddHom ℂ).range.toAddSubmonoid

/-- The not-finitely graded Witt algebra `W_n(G)` (`n : ℤ`). -/
abbrev WittGroup (G : AddSubgroup ℂ) (n : ℤ) :=
  WittAlgebra G intSubmonoid ⟨(n : ℂ), n, rfl⟩

/-- Basis element `L_{α, i}` of `W_n(G)`. -/
@[expose] noncomputable def WittGroup.L {G : AddSubgroup ℂ} {n : ℤ} (α : G) (i : ℤ) :
    WittGroup G n :=
  WittAlgebra.L G intSubmonoid ⟨(n : ℂ), n, rfl⟩ α ⟨(i : ℂ), i, rfl⟩

/-- Definitional unfolding of `WittGroup.L`. -/
theorem WittGroup.L_def {G : AddSubgroup ℂ} {n : ℤ} (α : G) (i : ℤ) :
    WittGroup.L (G := G) (n := n) α i =
      WittAlgebra.L G intSubmonoid ⟨(n : ℂ), n, rfl⟩ α ⟨(i : ℂ), i, rfl⟩ := rfl

/-- Bracket of two basis elements `L α i` and `L β j` in `W_n(G)`. -/
@[simp]
theorem WittGroup.lie_L {G : AddSubgroup ℂ} {n : ℤ} (α β : G) (i j : ℤ) :
    ⁅WittGroup.L (G := G) (n := n) α i, WittGroup.L (G := G) (n := n) β j⁆ =
      ((β : ℂ) - α) • WittGroup.L (α + β) (i + j) +
        ((j : ℂ) - i) • WittGroup.L (α + β) (i + j + n) := by
  unfold WittGroup.L
  rw [WittAlgebra.lie_L]
  have h1 : (⟨(i : ℂ), i, rfl⟩ : intSubmonoid) + ⟨(j : ℂ), j, rfl⟩ =
      ⟨((i + j : ℤ) : ℂ), i + j, rfl⟩ := Subtype.ext (Int.cast_add i j).symm
  have h2 : (⟨((i + j : ℤ) : ℂ), i + j, rfl⟩ : intSubmonoid) + ⟨(n : ℂ), n, rfl⟩ =
      ⟨((i + j + n : ℤ) : ℂ), i + j + n, rfl⟩ := Subtype.ext (Int.cast_add (i + j) n).symm
  rw [h1, h2]

end Papers.arxiv_2405_11108
