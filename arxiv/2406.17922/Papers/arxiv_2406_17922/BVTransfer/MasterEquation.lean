/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrey Losev, Dmitrii Sheptunov, Xin Geng,
   "On induced L-infinity action of diffeomorphisms on Cochains", arXiv:2406.17922,
   https://arxiv.org/abs/2406.17922, DOI: https://doi.org/10.1016/j.geomphys.2025.105723.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.DifferentialGraded.BVMasterEquation.Elimination
public import PaperLib.Algebra.DifferentialGraded.BVMasterEquation.ModuleMasterEq
public import PaperLib.Algebra.DifferentialGraded.LInfinityModule.Transfer

import PaperLib.Algebra.DifferentialGraded.BVMasterEquation.ModuleExtraction

/-!
# BV Master Equation, Semidirect $L \oplus M$ Extensions, and Homotopy Transfer (§§2.1–2.4)

Formalizes §§2.1–2.4 (Eqs. (1)–(19), `L76–252`) of Andrey Losev, Dmitrii Sheptunov, and Xin Geng,
*On induced L-infinity action of diffeomorphisms on Cochains* (`arXiv:2406.17922v1`):

* **§2.1 & §2.3 (`L76–93`, `L198–199`)**: `semidirectBracket`, `semidirectBracket_leibniz_iff`,
  `semidirectBracket_jacobi_iff`, `semidirectUnary`, `semidirectLInf_iff_isLInfinityModule`.
* **§2.2 (`L94–134`, Eqs. (1)–(3))**: `isClassicalMasterEquation_iff_parity_sum` and
  `bvInducedEffectiveAction_eq_extremum`.
* **§2.3 (`L135–200`, Eqs. (4)–(12))**: `cme_actionLieUnscaled_iff`, `cme_actionLieModule_iff`,
  `cme_actionLInfinity_iff`, `cme_actionLInfinityModule_iff`.
* **§2.4 (`L202–252`, Eqs. (13)–(19))**: `subcomplexZ`, `subcomplexA`, `projA`,
  `isCompl_subcomplexZ_subcomplexA`, `subcomplexA_acyclic`, `homotopy_conditions`,
  `bvModT_homotopyTransferBracket_eq_tree_sum`, `inducedBVAction`, and
  `isClassicalMasterEquation_inducedBVAction`.

## Source correspondence

Corresponds to Section 2, §§2.1–2.4 (`L76–252`, Eqs. (1)–(19)) of `arXiv:2406.17922v1`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators DirectSum TensorProduct

namespace Papers.arxiv_2406_17922.BVTransfer

open DifferentialGraded Superalgebra TauCeti

/-! ### 1. §2.1 & §2.3: Semidirect $L \oplus M$ Lie and $L_\infty$ extensions -/

section SemidirectExtension

variable {R L M : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M]

/-- Deformed skew-symmetric bracket on `L × M` extending `L` by an abelian `M` via
`T : L →ₗ[R] Module.End R M`: `[(x₁, m₁), (x₂, m₂)] = ([x₁, x₂], T x₁ m₂ - T x₂ m₁)`
(`L-infinity_action.tex:78–84`). -/
def semidirectBracket (T : L →ₗ[R] Module.End R M) (u v : L × M) : L × M :=
  (⁅u.1, v.1⁆, T u.1 v.2 - T v.1 u.2)

@[simp]
theorem semidirectBracket_apply (T : L →ₗ[R] Module.End R M) (u v : L × M) :
    semidirectBracket T u v = (⁅u.1, v.1⁆, T u.1 v.2 - T v.1 u.2) := by rfl

theorem semidirectBracket_self (T : L →ₗ[R] Module.End R M) (u : L × M) :
    semidirectBracket T u u = 0 := by
  ext <;> simp

theorem semidirectBracket_swap (T : L →ₗ[R] Module.End R M) (u v : L × M) :
    semidirectBracket T u v = -semidirectBracket T v u := by
  ext
  · exact (lie_skew u.1 v.1).symm
  · simp only [semidirectBracket_apply, Prod.snd_neg, neg_sub]

theorem semidirectBracket_neg_left (T : L →ₗ[R] Module.End R M) (u v : L × M) :
    semidirectBracket T (-u) v = -semidirectBracket T u v := by
  ext
  · simp only [semidirectBracket_apply, Prod.fst_neg, neg_lie]
  · simp only [semidirectBracket_apply, Prod.fst_neg, Prod.snd_neg, map_neg, LinearMap.neg_apply]
    abel

/-- **§2.1 (`L80–84`)** in Leibniz-Jacobi form: `semidirectBracket T` satisfies the Lie derivation
identity `⁅u, ⁅v, w⁆⁆ = ⁅⁅u, v⁆, w⁆ + ⁅v, ⁅u, w⁆⁆` on `L × M` if and only if `T` is a Lie algebra
representation (`T ⁅x, y⁆ = T x ∘ₗ T y - T y ∘ₗ T x`). -/
theorem semidirectBracket_leibniz_iff (T : L →ₗ[R] Module.End R M) :
    (∀ u v w : L × M,
        semidirectBracket T u (semidirectBracket T v w) =
          semidirectBracket T (semidirectBracket T u v) w +
            semidirectBracket T v (semidirectBracket T u w)) ↔
      ∀ x y : L, T ⁅x, y⁆ = T x ∘ₗ T y - T y ∘ₗ T x := by
  constructor
  · intro h x y
    refine LinearMap.ext fun m ↦ ?_
    have hm := congrArg Prod.snd (h (x, 0) (y, 0) (0, m))
    simp only [semidirectBracket_apply, map_zero, sub_zero, Prod.snd_add] at hm
    exact eq_sub_of_add_eq hm.symm
  · intro hrep u v w
    refine Prod.ext (leibniz_lie u.1 v.1 w.1) ?_
    have hxy := LinearMap.congr_fun (hrep u.1 v.1) w.2
    have hyz := LinearMap.congr_fun (hrep v.1 w.1) u.2
    have hxz := LinearMap.congr_fun (hrep u.1 w.1) v.2
    simp only [LinearMap.sub_apply, LinearMap.comp_apply] at hxy hyz hxz
    simp only [semidirectBracket_apply, Prod.snd_add, map_sub, hxy, hyz, hxz]
    abel

/-- **§2.1 (`L80–84`)** in cyclic Jacobi form: the cyclic sum of `semidirectBracket T` vanishes on
`L × M` if and only if `T` is a Lie algebra representation. -/
theorem semidirectBracket_jacobi_iff (T : L →ₗ[R] Module.End R M) :
    (∀ u v w : L × M,
        semidirectBracket T (semidirectBracket T u v) w +
          semidirectBracket T (semidirectBracket T v w) u +
          semidirectBracket T (semidirectBracket T w u) v = 0) ↔
      ∀ x y : L, T ⁅x, y⁆ = T x ∘ₗ T y - T y ∘ₗ T x := by
  rw [← semidirectBracket_leibniz_iff]
  have hrel : ∀ u v w : L × M,
      semidirectBracket T (semidirectBracket T u v) w +
        semidirectBracket T (semidirectBracket T v w) u +
        semidirectBracket T (semidirectBracket T w u) v =
      (semidirectBracket T (semidirectBracket T u v) w +
        semidirectBracket T v (semidirectBracket T u w)) -
        semidirectBracket T u (semidirectBracket T v w) := fun u v w ↦ by
    rw [semidirectBracket_swap T (semidirectBracket T v w) u,
      semidirectBracket_swap T w u, semidirectBracket_neg_left,
      semidirectBracket_swap T (semidirectBracket T u w) v]
    abel
  constructor <;> intro h u v w
  · exact (sub_eq_zero.mp ((hrel u v w).symm.trans (h u v w))).symm
  · rw [hrel, h u v w, sub_self]

/-- Semidirect unary differential on `L × M` (`(x, m) ↦ (0, d m)`) for extending `L` by `(M, d)`
(`L86–91`, `L198–199`). -/
def semidirectUnary (d : Module.End R M) : Module.End R (L × M) :=
  LinearMap.prod 0 (d.comp (LinearMap.snd R L M))

@[simp]
theorem semidirectUnary_apply (d : Module.End R M) (u : L × M) :
    semidirectUnary (L := L) d u = (0, d u.2) := by rfl

/-- **§2.1 & §2.3 (`L86–91`, `L198–199`)**: for homogeneous `d` (degree `1`) and alternating maps
`T p : ⋀^{p+1} L → End(M)` (degree `-p`), `IsLInfinityModule ℳ d T` is equivalent to the semidirect
$L_\infty$ extension identities on `L × M`: `(semidirectUnary d)² = 0`, unary-binary derivation on
`((x, 0), (0, m))`, and the higher Stasheff relations on `((x₀, 0), …, (x_{n+1}, 0), (0, m))`. -/
theorem semidirectLInf_iff_isLInfinityModule {ℳ : ℤ → Submodule R M}
    {d : Module.End R M} (hd_mem : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → d m ∈ ℳ (q + 1))
    {T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))}
    (hT_mem : ∀ (p : ℕ) ⦃q : ℤ⦄ (x : Fin (p + 1) → L) ⦃m : M⦄,
      m ∈ ℳ q → T p x m ∈ ℳ (q - (p : ℤ))) :
    IsLInfinityModule ℳ d T ↔
      semidirectUnary (L := L) d ∘ₗ semidirectUnary (L := L) d = 0 ∧
      (∀ (x : L) (m : M),
        semidirectUnary (L := L) d (0, T 0 ![x] m) =
          (0, T 0 ![x] (semidirectUnary (L := L) d (0, m)).2)) ∧
      (∀ (n : ℕ) (x : Fin (n + 2) → L) (m : M),
        d (T (n + 1) x m) - (-1 : ℤ) ^ (n + 1) • T (n + 1) x (d m) =
          linfChevalleyTerm T n x m - linfUnshuffleTerm T n x m) := by
  constructor
  · intro h
    refine ⟨LinearMap.ext fun ⟨x, m⟩ ↦ Prod.ext rfl ?_, fun x m ↦ Prod.ext rfl ?_,
      fun n x m ↦ ?_⟩
    · exact LinearMap.congr_fun h.d_sq_zero m
    · exact LinearMap.congr_fun (h.rel_zero x) m
    · simpa only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply] using
        LinearMap.congr_fun (h.rel_succ n x) m
  · rintro ⟨hd_sq, h0, hsucc⟩
    refine
      { d_mem := hd_mem
        d_sq_zero := LinearMap.ext fun m ↦ congrArg Prod.snd (LinearMap.congr_fun hd_sq (0, m))
        bracket_mem := hT_mem
        rel_zero := fun x ↦ LinearMap.ext fun m ↦ congrArg Prod.snd (h0 x m)
        rel_succ := fun n x ↦ LinearMap.ext fun m ↦ hsucc n x m }

end SemidirectExtension

/-! ### 2. §2.2 & §2.3: BV Classical Master Equation and $S_L, S_M, S_{L_\infty}, S_{M_\infty}$ -/

section BVActionsAndCME

/-- **Eq. (1) (`L108–111`)**: for any even BV action `S ∈ bvGrading R ι₀ ι₁ 0`, the Classical
Master Equation `{S, S} = 0` takes the coordinate-antifield form
`∑_a (-1)^{|η^a|} (∂_{η^a} S · ∂_{η_a^*} S + ∂_{η_a^*} S · ∂_{η^a} S) = 0`. -/
theorem isClassicalMasterEquation_iff_parity_sum {R ι₀ ι₁ : Type*} [CommRing R]
    [Fintype ι₀] [Fintype ι₁] {S : BVAlgebra R ι₀ ι₁} (hS : S ∈ bvGrading R ι₀ ι₁ 0) :
    IsClassicalMasterEquation S ↔
      (∑ u : ι₀ ⊕ ι₁, koszulSign (bvCoordParity u) (bvCoordParity u) •
        (bvDerivCoord u S * bvDerivAnti u S + bvDerivAnti u S * bvDerivCoord u S)) = 0 := by
  rw [isClassicalMasterEquation_iff, bvBracket_of_mem_zero_left_sum hS S]

/-- **Eq. (3) (`L130–133`)**: for a special linear contraction `c : LinearSpecialContraction dM dN`
and odd-field perturbation `T : ν₁ → Module.End R M`, there exists a unique critical point
`w_A` in the lifted Lagrangian subspace solving the Euler–Lagrange equation
`h ((d_M + A) (1 ⊗ i w_Z + w_A)) = 0`, and evaluating the action at `w_A` yields
`bvInducedEffectiveAction c T wZStar wZ`. -/
theorem bvInducedEffectiveAction_eq_extremum {R M N ν₀ ν₁ : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Fintype ν₁]
    {dM : Module.End R M} {dN : Module.End R N}
    (c : LinearSpecialContraction dM dN) (T : ν₁ → Module.End R M)
    (wZStar : Module.Dual R N) (wZ : N) :
    ∃! wA : BVAlgebra R ν₀ ν₁ ⊗[R] M,
      (wA ∈ lagrangianSubspace (bvContractionLTensor c (BVAlgebra R ν₀ ν₁)) ∧
        (bvContractionLTensor c (BVAlgebra R ν₀ ν₁)).homotopy
          ((dM.lTensor (BVAlgebra R ν₀ ν₁) + bvLiftPerturbation (R := R) ν₀ T)
            ((bvContractionLTensor c (BVAlgebra R ν₀ ν₁)).incl (1 ⊗ₜ[R] wZ) + wA)) = 0) ∧
      bvInducedEffectiveAction (ν₀ := ν₀) c T wZStar wZ =
        ((TensorProduct.rid R (BVAlgebra R ν₀ ν₁)).toLinearMap ∘ₗ
            wZStar.lTensor (BVAlgebra R ν₀ ν₁))
          ((bvContractionLTensor c (BVAlgebra R ν₀ ν₁)).proj
            ((dM.lTensor (BVAlgebra R ν₀ ν₁) + bvLiftPerturbation (R := R) ν₀ T)
              ((bvContractionLTensor c (BVAlgebra R ν₀ ν₁)).incl (1 ⊗ₜ[R] wZ) + wA))) := by
  let B := BVAlgebra R ν₀ ν₁
  let cB := bvContractionLTensor c B
  let A := bvLiftPerturbation (R := R) ν₀ T
  let wA := bvQuadCriticalAux cB A (Fintype.card ν₁ + 1) (1 ⊗ₜ[R] wZ)
  have hnil := lifted_homotopy_comp_pert_pow_eq_zero (R := R) ν₀ c T
  exact ⟨wA, ⟨⟨bvQuadCriticalAux_mem cB A _ _, bvQuadCriticalAux_homotopy_eq cB A hnil _⟩, rfl⟩,
    fun _ hy ↦ bvQuadCritical_unique cB A hnil _ hy.1.1 hy.1.2⟩

/-- **Eq. (5) (`L147–150`)**: over any commutative ring where `2` is invertible,
$S_L = f_{ab}^d c^a c^b c_d^*$ (`bvActionLieUnscaled f`) satisfies the Classical Master Equation
if and only if the skew-symmetric structure constants `f` satisfy the Jacobi identity. -/
theorem cme_actionLieUnscaled_iff {R ι₀ ι₁ : Type*} [CommRing R] [Invertible (2 : R)]
    [Fintype ι₀] [Fintype ι₁] {f : ι₁ → ι₁ → ι₁ → R}
    (hf : ∀ a b d, f a b d = -f b a d) :
    IsClassicalMasterEquation (bvActionLieUnscaled (R := R) (ι₀ := ι₀) f) ↔
      ∀ a b c e : ι₁,
        ∑ d : ι₁, (f a b d * f d c e + f b c d * f d a e + f c a d * f d b e) = 0 :=
  isClassicalMasterEquation_bvActionLieUnscaled_iff_of_invertible hf

/-- **Eq. (7) (`L158–161`)**: $S_M = c^a T_{aj}^i \varphi_i^* \varphi^j + \frac{1}{2} f_{ab}^d c^a
c^b c_d^*$ (`bvActionLieModule f T`) satisfies the Classical Master Equation if and only if `f`
satisfies the Jacobi identity and `T` is a Lie module representation (`[T_a, T_b] = f_{ab}^d T_d`).
-/
theorem cme_actionLieModule_iff {R ι₀ ι₁ : Type*} [CommRing R] [Invertible (2 : R)]
    [Fintype ι₀] [Fintype ι₁] {f : ι₁ → ι₁ → ι₁ → R}
    (hf : ∀ a b d, f a b d = -f b a d) (T : ι₁ → ι₀ → ι₀ → R) :
    IsClassicalMasterEquation (bvActionLieModule (R := R) f T) ↔
      (∀ a b c e : ι₁,
        ∑ d : ι₁, (f a b d * f d c e + f b c d * f d a e + f c a d * f d b e) = 0) ∧
      (∀ (a b : ι₁) (i j : ι₀),
        ∑ k : ι₀, (T a i k * T b k j - T b i k * T a k j) = ∑ d : ι₁, f a b d * T d i j) :=
  isClassicalMasterEquation_bvActionLieModule_iff hf T

/-- **Eq. (9) (`L172–174`)**: the $L_\infty$-algebra BV action `bvActionLInfinity N m` satisfies
the Classical Master Equation if and only if all Stasheff quadratic coefficients
`linfStasheffCoeff N m n x e` (`n < 2 N`) vanish. -/
theorem cme_actionLInfinity_iff {R ν₀ ν₁ : Type*} [Field R] [CharZero R]
    [Fintype ν₀] [Fintype ν₁] {N : ℕ} {m : ∀ n : ℕ, (Fin n → ν₀ ⊕ ν₁) → (ν₀ ⊕ ν₁) → R}
    (hsymm : ∀ n ≤ N, ∀ e, IsGradedSymmCoeff (fun x : Fin n → ν₀ ⊕ ν₁ ↦ m n x e))
    (hpar : IsLInfinityParity N m) :
    IsClassicalMasterEquation (bvActionLInfinity (R := R) N m) ↔
      ∀ n < 2 * N, ∀ (x : Fin n → ν₀ ⊕ ν₁) (e : ν₀ ⊕ ν₁), linfStasheffCoeff N m n x e = 0 :=
  isClassicalMasterEquation_bvActionLInfinity_iff hsymm hpar

/-- **Eq. (12) (`L194–196`)**: the $L_\infty$-module BV action
`bvActionLInfinityModule bL bM d N T` satisfies `{S_{M_\infty}, S_{M_\infty}} = 0` if and only if
`truncateBrackets N T` endows `(M, ℳ, d)` with an `IsLInfinityModule` structure over `L`. -/
theorem cme_actionLInfinityModule_iff {R L M ι₁ ν₀ ν₁ : Type*} [Field R] [CharZero R]
    [LieRing L] [LieAlgebra R L] [AddCommGroup M] [Module R M]
    [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
    (bM : Module.Basis (ν₀ ⊕ ν₁) R M) (deg : ν₀ ⊕ ν₁ → ℤ)
    (hbM : ∀ i, bM i ∈ ℳ (deg i))
    (hdeg : ∀ i, (Even (deg i) ↔ ∃ i₀ : ν₀, i = .inl i₀) ∧
      (Odd (deg i) ↔ ∃ i₁ : ν₁, i = .inr i₁))
    {d : Module.End R M} (hd_mem : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → d m ∈ ℳ (q + 1))
    {N : ℕ} {T : ∀ p : ℕ, AlternatingMap R L (Module.End R M) (Fin (p + 1))}
    (hT_mem : ∀ p < N, ∀ ⦃q : ℤ⦄ (x : Fin (p + 1) → L) ⦃m : M⦄,
      m ∈ ℳ q → T p x m ∈ ℳ (q - (p : ℤ))) :
    IsClassicalMasterEquation (bvActionLInfinityModule bL bM d N T) ↔
      IsLInfinityModule ℳ d (truncateBrackets N T) :=
  isClassicalMasterEquation_bvActionLInfinityModule_iff bL bM deg hbM hdeg hd_mem hT_mem

end BVActionsAndCME

/-! ### 3. §2.4: Subcomplex contraction $M = M_Z \oplus M_A$ and BV homotopy transfer -/

section HomotopyTransferBV

section SubcomplexDecomposition

variable {R M N : Type*} [Ring R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {dM : Module.End R M} {dN : Module.End R N}

/-- Distinguished subcomplex $M_Z = \mathrm{im}(\iota) \subseteq M$ of dual cochain forms
(`L213`, `L262–267`). -/
def subcomplexZ (c : LinearSpecialContraction dM dN) : Submodule R M :=
  LinearMap.range c.incl

/-- Acyclic subcomplex $M_A = \ker(\pi) \subseteq M$ of forms with vanishing chain pairings
(`L213`, `L257–260`, Eq. (20)). -/
def subcomplexA (c : LinearSpecialContraction dM dN) : Submodule R M :=
  LinearMap.ker c.proj

/-- Projector $\mathrm{Proj}_{M_A} = \mathrm{id}_M - \iota \circ \pi$ onto $M_A$ along $M_Z$
(`L217`). -/
def projA (c : LinearSpecialContraction dM dN) : Module.End R M :=
  LinearMap.id - c.incl ∘ₗ c.proj

@[simp]
theorem projA_apply (c : LinearSpecialContraction dM dN) (x : M) :
    projA c x = x - c.incl (c.proj x) := by rfl

/-- **Eq. (14) (`L212–214`) & Eq. (20) (`L265–267`)**: `M` decomposes as the internal direct sum
$M = M_Z \oplus M_A$ of `dM`-invariant subcomplexes (`dM (M_Z) ⊆ M_Z` and `dM (M_A) ⊆ M_A`). -/
theorem isCompl_subcomplexZ_subcomplexA (c : LinearSpecialContraction dM dN) :
    IsCompl (subcomplexZ c) (subcomplexA c) ∧
      (∀ x ∈ subcomplexZ c, dM x ∈ subcomplexZ c) ∧
      (∀ x ∈ subcomplexA c, dM x ∈ subcomplexA c) := by
  refine ⟨⟨disjoint_iff.mpr (eq_bot_iff.mpr ?_), codisjoint_iff.mpr (eq_top_iff.mpr ?_)⟩,
    ?_, ?_⟩
  · rintro x ⟨⟨y, rfl⟩, hxA⟩
    change c.proj (c.incl y) = 0 at hxA
    rw [c.proj_incl_apply] at hxA
    rw [hxA, map_zero]
    exact Submodule.zero_mem ⊥
  · intro x _
    refine Submodule.mem_sup.mpr ⟨c.incl (c.proj x), ⟨c.proj x, rfl⟩, x - c.incl (c.proj x), ?_,
      add_sub_cancel _ _⟩
    change c.proj (x - c.incl (c.proj x)) = 0
    rw [map_sub, c.proj_incl_apply, sub_self]
  · rintro _ ⟨y, rfl⟩
    exact ⟨dN y, (c.dM_incl_apply y).symm⟩
  · intro x hx
    change c.proj (dM x) = 0
    rw [c.proj_dM_apply, hx, map_zero]

/-- **Acyclicity of $M_A$ (`L215`)**: every cocycle `x ∈ subcomplexA c` (`dM x = 0`) is the
coboundary `dM (c.homotopy x)` of `c.homotopy x ∈ subcomplexA c`. -/
theorem subcomplexA_acyclic (c : LinearSpecialContraction dM dN)
    {x : M} (hxA : x ∈ subcomplexA c) (hdx : dM x = 0) :
    c.homotopy x ∈ subcomplexA c ∧ dM (c.homotopy x) = x := by
  refine ⟨c.proj_homotopy_apply x, ?_⟩
  have hip := c.incl_proj_apply x
  rw [hxA, map_zero, hdx, map_zero, sub_zero] at hip
  exact (sub_eq_zero.mp hip.symm).symm

/-- **Eq. (15) (`L216–218`)**: the contracting homotopy `h = c.homotopy`
satisfies `h Q + Q h = Proj_{M_A}`, `h² = 0`, and `h|_{M_Z} = 0`. -/
theorem homotopy_conditions (c : LinearSpecialContraction dM dN) :
    c.homotopy ∘ₗ dM + dM ∘ₗ c.homotopy = projA c ∧
      c.homotopy ∘ₗ c.homotopy = 0 ∧
      ∀ x ∈ subcomplexZ c, c.homotopy x = 0 := by
  refine ⟨?_, c.homotopy_comp_homotopy, ?_⟩
  · rw [add_comm]
    exact c.dM_comp_homotopy_add_homotopy_comp_dM
  · rintro _ ⟨y, rfl⟩
    exact c.homotopy_incl_apply y

end SubcomplexDecomposition

section InducedMasterAction

attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

variable {R L M N : Type*} [Field R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  {dM : Module.End R M} {dN : Module.End R N}

private lemma ghostMonomial_comp_perm {ι₁ ν₀ ν₁ : Type*} {m : ℕ} (a : Fin m → ι₁)
    (σ : Equiv.Perm (Fin m)) :
    bvCoordMonomial (R := R) (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a (σ k))) =
      Equiv.Perm.sign σ •
        bvCoordMonomial (R := R) (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k)) := by
  have hks : ∀ π : Equiv.Perm (Fin m), koszulPermSign π (fun _ ↦ 1) = Equiv.Perm.sign π := by
    let f : Equiv.Perm (Fin m) →* ℤˣ :=
      { toFun := fun π ↦ koszulPermSign π (fun _ ↦ 1)
        map_one' := koszulPermSign_refl _
        map_mul' := fun π₁ π₂ ↦ koszulPermSign_mul π₁ π₂ _ }
    intro π
    change f π = Equiv.Perm.sign π
    refine Equiv.Perm.swap_induction_on π (by simp) fun {τ} u v huv ih ↦ ?_
    rw [map_mul, map_mul, ih, Equiv.Perm.sign_swap huv]
    congr 1
    have hlt : 0 + 1 < m := by
      have hne : u.val ≠ v.val := fun h ↦ huv (Fin.ext h)
      omega
    let a0 : Fin m := ⟨0, by omega⟩
    let a1 : Fin m := ⟨1, hlt⟩
    obtain ⟨g, hg⟩ := Equiv.Perm.isConj_swap (by simp [a0, a1, Fin.ext_iff] : a0 ≠ a1) huv
    have hconj : Equiv.swap u v =
        (g : Equiv.Perm (Fin m)) * Equiv.swap a0 a1 * (g : Equiv.Perm (Fin m))⁻¹ := by
      rw [SemiconjBy.eq hg, mul_inv_cancel_right]
    rw [hconj, map_mul, map_mul, map_inv, mul_comm (f g), mul_assoc, mul_inv_cancel, mul_one]
    exact koszulPermSign_adjSwap (fun _ ↦ 1) 0 hlt
  have hcomp : (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a (σ k))) =
      (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k)) ∘ σ := rfl
  rw [hcomp, bvCoordMonomial_comp_perm σ,
    show bvCoordParity ∘ (fun k ↦ ghostCoord (ν₀ := ν₀) (ν₁ := ν₁) (a k)) = fun _ ↦ 1 from
      funext fun _ ↦ rfl,
    hks σ]

/-- **Eqs. (12) & (17)–(19) (`L195`, `L236–249`)**: in `BVAlgebra R ν₀ (ι₁ ⊕ ν₁)`, the
`((p + 1)!)⁻¹`-weighted sum of the antisymmetrized `homotopyTransferBracket` equals the unweighted
sum of the tree operators `π ∘ T_{a₀} ∘ h ∘ ⋯ ∘ h ∘ T_{a_p} ∘ ι` because Grassmann-odd ghost
monomials `c^{a₀}⋯c^{a_p}` absorb `Equiv.Perm.sign σ`. -/
theorem bvModT_homotopyTransferBracket_eq_tree_sum [CharZero R] {ι₁ ν₀ ν₁ : Type*}
    [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) (bN : Module.Basis (ν₀ ⊕ ν₁) R N)
    (c : LinearContraction dM dN) (ρ : L →ₗ⁅R⁆ Module.End R M) (K : ℕ) :
    bvModT bL bN K (homotopyTransferBracket c ρ) =
      ∑ p ∈ Finset.range K, (-1 : ℤ) ^ (p.choose 2) •
        ∑ a : Fin (p + 1) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
          bN.repr ((c.proj ∘ₗ htOp c ρ p (fun k ↦ bL (a k)) ∘ₗ c.incl) (bN j)) i •
            (bvCoordMonomial (fun k ↦ ghostCoord (a k)) * bvGradedAnti i * bvGradedField j) := by
  rw [bvModT_def]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [smul_comm (((p + 1).factorial : R)⁻¹)]
  congr 1
  have hfac : (((p + 1).factorial : R)) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p + 1))
  apply smul_right_injective (BVAlgebra R ν₀ (ι₁ ⊕ ν₁)) hfac
  dsimp only
  rw [smul_smul, mul_inv_cancel₀ hfac, one_smul]
  let tree (a : Fin (p + 1) → ι₁) (i j : ν₀ ⊕ ν₁) : R :=
    bN.repr ((c.proj ∘ₗ htOp c ρ p (fun k ↦ bL (a k)) ∘ₗ c.incl) (bN j)) i
  let mon (a : Fin (p + 1) → ι₁) (i j : ν₀ ⊕ ν₁) : BVAlgebra R ν₀ (ι₁ ⊕ ν₁) :=
    bvCoordMonomial (fun k ↦ ghostCoord (a k)) * bvGradedAnti i * bvGradedField j
  have hbr : ∀ (a : Fin (p + 1) → ι₁) (i j : ν₀ ⊕ ν₁),
      bN.repr (homotopyTransferBracket c ρ p (fun k ↦ bL (a k)) (bN j)) i =
        ∑ σ : Equiv.Perm (Fin (p + 1)), Equiv.Perm.sign σ • tree (a ∘ σ) i j := fun a i j ↦ by
    rw [← bN.coord_apply, homotopyTransferBracket_apply, LinearMap.sum_apply, map_sum]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [LinearMap.smul_apply, Units.smul_def, map_zsmul, ← Units.smul_def, bN.coord_apply]
    rfl
  simp_rw [hbr]
  have hswap : (∑ a : Fin (p + 1) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
        (∑ σ : Equiv.Perm (Fin (p + 1)), Equiv.Perm.sign σ • tree (a ∘ σ) i j) • mon a i j) =
      ∑ σ : Equiv.Perm (Fin (p + 1)),
        ∑ a : Fin (p + 1) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
          tree a i j • mon a i j := by
    simp_rw [Finset.sum_smul]
    conv_lhs =>
      arg 2; ext a; arg 2; ext i; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    let ePerm : (Fin (p + 1) → ι₁) ≃ (Fin (p + 1) → ι₁) :=
      Equiv.arrowCongr σ.symm (Equiv.refl ι₁)
    refine Fintype.sum_equiv ePerm _ _ fun a ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ ?_
    have he : ePerm a = a ∘ σ := by
      ext k; simp [ePerm, Equiv.arrowCongr]
    have hm : mon (a ∘ σ) i j = Equiv.Perm.sign σ • mon a i j := by
      dsimp only [mon, Function.comp_apply]
      rw [ghostMonomial_comp_perm a σ, Units.smul_def, smul_mul_assoc, smul_mul_assoc,
        ← Units.smul_def]
    rw [he, hm, Units.smul_def, zsmul_eq_mul, mul_comm, mul_smul, Int.cast_smul_eq_zsmul R,
      ← Units.smul_def]
  change _ = ((p + 1).factorial : R) • ∑ a : Fin (p + 1) → ι₁, ∑ i : ν₀ ⊕ ν₁, ∑ j : ν₀ ⊕ ν₁,
    tree a i j • mon a i j
  rw [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul R]

/-- Induced BV action $S^{\mathrm{ind}}$ on `(N, dN)` obtained by homotopy transfer along
`c : LinearContraction dM dN` (`L235–251`, Eqs. (17)–(19)). -/
def inducedBVAction {ι₁ ν₀ ν₁ : Type*} [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) (bN : Module.Basis (ν₀ ⊕ ν₁) R N)
    (dN : Module.End R N) (c : LinearContraction dM dN) (ρ : L →ₗ⁅R⁆ Module.End R M) (K : ℕ) :
    BVAlgebra R ν₀ (ι₁ ⊕ ν₁) :=
  bvActionLInfinityModule bL bN dN K (homotopyTransferBracket c ρ)

/-- **§2.4 Master Theorem (`L206–252`, Eqs. (13)–(19))**: when `ρ` is a degree-`0` Lie module
representation on `(M, ℳ, dM)` commuting with `dM` (`[T_a, Q] = 0`, Eq. (13)), and `c` is a
degree-preserving contraction onto a bounded finite free complex `(N, 𝒩, dN)` supported in `[a, b]`
with `b - a < K`, the induced BV action `inducedBVAction bL bN dN c ρ K` satisfies the Classical
Master Equation `{S^{\mathrm{ind}}, S^{\mathrm{ind}}} = 0`. -/
theorem isClassicalMasterEquation_inducedBVAction [CharZero R] {ι₁ ν₀ ν₁ : Type*}
    [Fintype ι₁] [Fintype ν₀] [Fintype ν₁]
    (bL : Module.Basis ι₁ R L) (ℳ : ℤ → Submodule R M)
    {𝒩 : ℤ → Submodule R N} [DirectSum.Decomposition 𝒩]
    (bN : Module.Basis (ν₀ ⊕ ν₁) R N) (deg : ν₀ ⊕ ν₁ → ℤ)
    (hbN : ∀ i, bN i ∈ 𝒩 (deg i))
    (hdeg : ∀ i, (Even (deg i) ↔ ∃ i₀ : ν₀, i = .inl i₀) ∧
      (Odd (deg i) ↔ ∃ i₁ : ν₁, i = .inr i₁))
    (c : LinearContraction dM dN) (hdM_sq : dM ∘ₗ dM = 0)
    (hdN_mem : ∀ ⦃q : ℤ⦄ ⦃y : N⦄, y ∈ 𝒩 q → dN y ∈ 𝒩 (q + 1))
    (hincl : ∀ ⦃q : ℤ⦄ ⦃y : N⦄, y ∈ 𝒩 q → c.incl y ∈ ℳ q)
    (hproj : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → c.proj m ∈ 𝒩 q)
    (hhom : ∀ ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → c.homotopy m ∈ ℳ (q - 1))
    (ρ : L →ₗ⁅R⁆ Module.End R M)
    (hρ_mem : ∀ (l : L) ⦃q : ℤ⦄ ⦃m : M⦄, m ∈ ℳ q → ρ l m ∈ ℳ q)
    (hρ_comm : ∀ l : L, dM ∘ₗ ρ l = ρ l ∘ₗ dM)
    {a b : ℤ} (hsupp : ∀ q : ℤ, q < a ∨ b < q → 𝒩 q = ⊥)
    {K : ℕ} (hK : b - a < (K : ℤ)) :
    IsClassicalMasterEquation (inducedBVAction bL bN dN c ρ K) := by
  have hinf := isLInfinityModule_homotopyTransfer c hdM_sq ℳ 𝒩 hdN_mem hincl hproj hhom ρ
    hρ_mem hρ_comm
  have hvan : ∀ p ≥ K, homotopyTransferBracket c ρ p = 0 := fun p hp ↦
    homotopyTransferBracket_eq_zero_of_bounded c hdM_sq ℳ 𝒩 hdN_mem hincl hproj hhom ρ
      hρ_mem hρ_comm hsupp (by omega)
  exact (isClassicalMasterEquation_bvActionLInfinityModule_iff_of_vanish bL bN deg hbN hdeg
    hdN_mem (fun p _ _ x _ hm ↦ hinf.bracket_mem p x hm) hvan).mpr hinf

end InducedMasterAction

end HomotopyTransferBV

end Papers.arxiv_2406_17922.BVTransfer

end
