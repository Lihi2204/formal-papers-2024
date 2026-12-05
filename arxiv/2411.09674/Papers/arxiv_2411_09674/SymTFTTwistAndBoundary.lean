module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Apruzzi, Sakura Schafer-Nameki,
   Alison Warman, "Non-Invertible Symmetries in 6d from Green-Schwarz Automorphisms",
   arXiv:2411.09674 (v1), https://arxiv.org/abs/2411.09674v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.Cohomology.RelativeCoefficient
public import PaperLib.AlgebraicTopology.Duality.LefschetzDuality
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2411_09674.CartanAndWeyl
public import Papers.arxiv_2411_09674.CollarAndFourier

/-!
# SymTFT Twist Defects, Bulk $S_3$ Gauging, Boundary Matching, and Bosonic DW Presentation

Formalization of `arXiv:2411.09674v1` Section 4.2.2–4.2.4, Appendix B.2, and Appendix C:
1. Relative Lefschetz duality on $(M_6^{\ge 0}, M_{5|0})$, Dirichlet homology trivialization
   $H_3(M_5, M_5; \mathbb{Z}_2) = 0$, and cohomological restriction vanishing.
2. Quantum-torus 3-surface algebra `SymTFTTwistAlgebra` and exact twist-defect fusion derivations
   `(4.54)–(4.59)` and Appendix B.2 on $(M_6^{[0,\epsilon]} \cup M_6^{\ge \epsilon})$.
3. Bulk $S_3$ gauging: $S_3$-invariant combinations `(4.60)–(4.62)`, orbit/stabilizer polarization
   matching `(4.65)`, stacking with $\mathcal{Z}_{Y, M_6^{\ge 0}}$, condensation identifications
   `(4.69)`, all 8 boundary fusion laws `(4.70)`, and 't Hooft anomaly bridge.
4. Appendix C bosonic 7d Dijkgraaf–Witten presentation: $K$-matrix spin mismatch `(0, 0, 1/2)`
   vs `so8Spin` `(1/2, 1/2, 1/2)`, interface actions, and sharp repair of the
   $D_6^{(I)} \leftrightarrow D_6^{(J)}$ swap (`D_6^{(J)} \tau`, `D_6^{(I)} \tau\sigma\tau`).
-/

public section
noncomputable section

open CategoryTheory Limits MonoidalCategory Matrix Topology TauCeti

namespace Papers.arxiv_2411_09674

universe w

/-! ## 1. Lefschetz Duality and Dirichlet Boundary Trivialization -/

section LefschetzAndDirichlet

/-- Relative singular homology of a space relative to itself vanishes: $H_n(M, M; R) = 0$
(Sec. 4.2.4, Dirichlet cycle trivialization). -/
theorem isZero_singularHomology_ofSubset_univ {C : Type*} [Category C] [Abelian C]
    [HasCoproducts.{w} C] (X : TopCat.{w}) (R : C) (n : ℕ) :
    IsZero ((TopPair.ofSubset (Set.univ : Set X)).singularHomology R n) :=
  let P := TopPair.ofSubset (Set.univ : Set X)
  (IsZero.iff_id_eq_zero _).mpr ((P.singularHomologyMap_id R n).symm.trans
    (TopPair.singularHomologyMap_eq_zero_of_fac (𝟙 P) R
      (TopCat.ofHom ⟨fun x ↦ ⟨x, Set.mem_univ x⟩, by fun_prop⟩) (TopCat.ext fun _ ↦ rfl) n))

/-- Degree-3 specialization over $\mathbb{Z}_2$: $H_3(M_5, M_5; \mathbb{Z}_2) = 0$ (Sec. 4.2.4).
-/
theorem isZero_dirichlet_self_homology_three (M₅ : TopCat.{w}) :
    IsZero ((TopPair.ofSubset (Set.univ : Set M₅)).singularHomology
      (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) 3) :=
  isZero_singularHomology_ofSubset_univ M₅ _ 3

/-- Any map $M_5 \to X_6$ factoring through the Dirichlet boundary locus $A \hookrightarrow X_6$
trivializes pullbacks of relative cohomology classes $c_3 \in H^3(X_6, A; \mathbb{Z}_2)$. -/
theorem singularCohomologyMap_eq_zero_of_fac_map {Q : TopPair.{w}} {M₅ : TopCat.{w}}
    (i : M₅ ⟶ Q.fst) (j : M₅ ⟶ Q.snd) (hij : j ≫ Q.map = i) (n : ℕ)
    (c : Q.singularCohomology (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) (ZMod 2)
      (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) n) :
    TopCat.singularCohomologyMap i n
      (Q.singularCohomologyπ (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) (ZMod 2)
        (ModuleCat.of (ZMod 2) (ULift.{w} (ZMod 2))) n c) = 0 := by
  rw [← hij, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply (g := TopCat.singularCohomologyMap Q.map n),
    Q.singularCohomologyπ_comp_singularCohomologyMap]; simp

/-- Relative Lefschetz duality isomorphism
$H^3(M_6^{\ge 0}, M_{5|0}; \mathbb{Z}_2) \simeq_{\mathbb{Z}_2} H_3(M_6^{\ge 0}; \mathbb{Z}_2)$
(Sec. 4.2.2). -/
def lefschetzRelToAbsThreeEquiv {P : TopPair.{0}}
    (hP : TopPair.IsLefschetzDualityPair (ZMod 2) 6 P) :
    P.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
        (𝟙_ (ModuleCat.{0} (ZMod 2))) 3 ≃ₗ[ZMod 2]
      ((_root_.AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} (ZMod 2)) 3).obj
        (𝟙_ (ModuleCat.{0} (ZMod 2)))).obj P.fst :=
  hP.capRelToAbsEquiv (by decide : 3 + 3 = 6)

/-- Complementary Lefschetz duality isomorphism
$H^3(M_6^{\ge 0}; \mathbb{Z}_2) \simeq_{\mathbb{Z}_2} H_3(M_6^{\ge 0}, M_{5|0}; \mathbb{Z}_2)$
(Sec. 4.2.2). -/
def lefschetzAbsToRelThreeEquiv {P : TopPair.{0}}
    (hP : TopPair.IsLefschetzDualityPair (ZMod 2) 6 P) :
    P.fst.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
        (𝟙_ (ModuleCat.{0} (ZMod 2))) 3 ≃ₗ[ZMod 2]
      P.singularHomology (C := ModuleCat.{0} (ZMod 2)) (𝟙_ (ModuleCat.{0} (ZMod 2))) 3 :=
  hP.capAbsToRelEquiv (by decide : 3 + 3 = 6)

/-- Over any field $k$, every $k$-vector space is torsion-free (`Submodule.torsion k V = ⊥`). -/
theorem torsion_eq_bot_of_field (k V : Type*) [Field k] [AddCommGroup V] [Module k V] :
    Submodule.torsion k V = ⊥ :=
  (Submodule.isTorsionFree_iff_torsion_eq_bot (R := k)).mp inferInstance

/-- Direct $\mathbb{Z}_2$-bilinear Lefschetz pairing
$H^3(M_6^{\ge 0}; \mathbb{Z}_2) \times H^3(M_6^{\ge 0}, M_{5|0}; \mathbb{Z}_2) \to \mathbb{Z}_2$
without torsion quotient. -/
def lefschetzMidPairingZMod2 {P : TopPair.{0}}
    (hP : TopPair.IsLefschetzDualityPair (ZMod 2) 6 P)
    [∀ m, Projective (P.singularHomology (C := ModuleCat.{0} (ZMod 2))
      (𝟙_ (ModuleCat.{0} (ZMod 2))) m)] :
    P.fst.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
        (𝟙_ (ModuleCat.{0} (ZMod 2))) 3 →ₗ[ZMod 2]
      P.singularCohomology (𝟙_ (ModuleCat.{0} (ZMod 2))) (ZMod 2)
        (𝟙_ (ModuleCat.{0} (ZMod 2))) 3 →ₗ[ZMod 2] ZMod 2 :=
  ((hP.lefschetzPairingModTorsion (by decide : 3 + 3 = 6)).comp
    (Submodule.quotEquivOfEqBot _ (torsion_eq_bot_of_field (ZMod 2) _)).symm.toLinearMap).compl₂
    (Submodule.quotEquivOfEqBot _ (torsion_eq_bot_of_field (ZMod 2) _)).symm.toLinearMap

/-- Perfection of `lefschetzMidPairingZMod2` when $H_3(M_6^{\ge 0}, M_{5|0}; \mathbb{Z}_2)$
is finite-dimensional. -/
theorem isPerfPair_lefschetzMidPairingZMod2 {P : TopPair.{0}}
    (hP : TopPair.IsLefschetzDualityPair (ZMod 2) 6 P)
    [∀ m, Projective (P.singularHomology (C := ModuleCat.{0} (ZMod 2))
      (𝟙_ (ModuleCat.{0} (ZMod 2))) m)]
    [Module.Finite (ZMod 2) (P.singularHomology (C := ModuleCat.{0} (ZMod 2))
      (𝟙_ (ModuleCat.{0} (ZMod 2))) 3)] :
    (lefschetzMidPairingZMod2 hP).IsPerfPair :=
  let hperf := hP.isPerfPair_lefschetzPairingModTorsion (by decide : 3 + 3 = 6)
  let q {A : Type} [AddCommGroup A] [Module (ZMod 2) A] :=
    (Submodule.quotEquivOfEqBot _ (torsion_eq_bot_of_field (ZMod 2) A)).symm
  ⟨q.dualMap.bijective.comp (hperf.bijective_left.comp q.bijective),
    q.dualMap.bijective.comp (hperf.bijective_right.comp q.bijective)⟩

/-- Genuine topological witness: $(D^6, S^5)$ is a 6-dimensional $\mathbb{Z}_2$-oriented
Lefschetz duality pair (`TauCeti.isLefschetzDualityPair_diskBoundaryPair`). -/
theorem disk6Boundary_isLefschetzDualityPair :
    TopPair.IsLefschetzDualityPair (ZMod 2) 6 (TauCeti.diskBoundaryPair.{0} 6) :=
  TauCeti.isLefschetzDualityPair_diskBoundaryPair (ZMod 2) 5

/-- Collar–Lefschetz normalization identity tying $([0,1] \times M_5, \{0,1\} \times M_5)$ and
a 6d Lefschetz pair $P_1$ to `gaugingNorm5` and inverse Euler counterterm (Sec. 4.2.2). -/
theorem collar_lefschetz_twist_norm (M₅ : Type) [TopologicalSpace M₅] (P₁ : TopPair.{0})
    (hP₁ : TopPair.IsLefschetzDualityPair (ZMod 2) 6 P₁)
    (hfin : ∀ k ≤ 6, Finite (P₁.fst.singularCohomology
      (ModuleCat.of (ZMod 2) (ZMod 2)) (ZMod 2) (ModuleCat.of (ZMod 2) (ZMod 2)) k)) :
    relGaugingNorm6 (collarPair M₅) = gaugingNorm5 (TopCat.of M₅) ∧
      modTwoRelCohCard (collarPair M₅) 3 = modTwoCohCard (TopCat.of M₅) 2 ∧
      relGaugingNorm6 P₁ ^ 2 * (modTwoRelCohCard P₁ 3 : ℚ) =
        (eulerCounterterm6 P₁.fst)⁻¹ * (relGaugingNorm6 P₁ / gaugingNorm6 P₁.fst) :=
  ⟨relGaugingNorm6_collarPair M₅, modTwoRelCohCard_collarPair_succ M₅ 2,
    relGaugingNorm6_sq_mul_mid P₁ hP₁ hfin⟩
end LefschetzAndDirichlet

/-! ## 2. Quantum-Torus 3-Surface Algebra and Twist-Defect Fusions (Sec. 4.2.2–4.2.3, App. B.2) -/

section TwistDefectAlgebra
private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl
private lemma module_zmod2_add_self {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by rw [← two_smul (ZMod 2) x]; exact zero_smul (ZMod 2) x

/-- Over $\mathbb{Z}_2$, every alternating bilinear form is symmetric. -/
theorem isSymm_of_isAlt_zmod2 {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {B : LinearMap.BilinForm (ZMod 2) V} (hAlt : B.IsAlt) : B.IsSymm := ⟨fun x y ↦ by
  have h0 := hAlt (x + y)
  simp only [map_add, LinearMap.add_apply, hAlt x, hAlt y, zero_add, add_zero] at h0
  rcases zmod2_cases (B x y) with h | h <;> rcases zmod2_cases (B y x) with h' | h' <;>
    rw [h, h'] at h0 ⊢ <;> exact absurd h0 (by decide)⟩

/-- The Heisenberg 2-cocycle $\beta((u_1, v_1), (u_2, v_2)) = B(u_1, u_2) + B(v_1, v_2) +
B(v_1, u_2)$ governing products of $D_3^{(S)}(u) D_3^{(C)}(v)$ in the 7d $\mathfrak{so}(8)$
SymTFT. -/
@[expose] def twistCocycle {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V) : (V × V) →ₗ[ZMod 2] (V × V) →ₗ[ZMod 2] ZMod 2 :=
  LinearMap.mk₂ (ZMod 2) (fun p₁ p₂ ↦ B p₁.1 p₂.1 + B p₁.2 p₂.2 + B p₁.2 p₂.1)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)

@[simp] theorem twistCocycle_apply {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V) (p₁ p₂ : V × V) :
    twistCocycle B p₁ p₂ = B p₁.1 p₂.1 + B p₁.2 p₂.2 + B p₁.2 p₂.1 := rfl
theorem twistCocycle_zero_left {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V) (p : V × V) : twistCocycle B (0, 0) p = 0 := by simp
theorem twistCocycle_zero_right {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (B : LinearMap.BilinForm (ZMod 2) V) (p : V × V) : twistCocycle B p (0, 0) = 0 := by simp

/-- Associative $\mathbb{C}$-algebra of 3-surface defect operators $D_3^{(I)}(M_3)$ on a finite
$\mathbb{Z}_2$-space $V$ with intersection form $B$ (twisted group algebra $\mathbb{C}_\beta[V
\times V]$). -/
@[ext]
structure SymTFTTwistAlgebra {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
    (B : LinearMap.BilinForm (ZMod 2) V) where
  /-- Coefficient of the operator basis element $D_3^{(S)}(p.1) D_3^{(C)}(p.2)$. -/
  toFun : V × V → ℂ

/-- Coordinate pair in `V × V` corresponding to `D_3^{(I)}(x)`. -/
@[expose] def twistCoord {V : Type*} [AddCommGroup V] : TrialityLabel → V → V × V
  | .S, x => (x, 0) | .C, x => (0, x) | .V, x => (x, x)

@[simp] theorem twistCoord_S {V : Type*} [AddCommGroup V] (x : V) :
    twistCoord .S x = (x, 0) := rfl
@[simp] theorem twistCoord_C {V : Type*} [AddCommGroup V] (x : V) :
    twistCoord .C x = (0, x) := rfl
@[simp] theorem twistCoord_V {V : Type*} [AddCommGroup V] (x : V) :
    twistCoord .V x = (x, x) := rfl

section AlgebraInst
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  {B : LinearMap.BilinForm (ZMod 2) V}
private lemma sum_ite_zero_left (B : LinearMap.BilinForm (ZMod 2) V) (c : ℂ)
    (g : V × V → ℂ) (p : V × V) :
    (∑ q : V × V, @ite ℂ (q = (0, 0)) (Classical.propDecidable _) c 0 *
      g (p - q) * modTwoSign (twistCocycle B q (p - q))) = c * g p := by
  rw [Finset.sum_eq_single (0, 0) (fun q _ hq ↦ by simp [hq])
    (fun h ↦ absurd (Finset.mem_univ _) h), show ((0 : V), (0 : V)) = 0 from rfl, sub_zero]
  simp
private lemma sum_ite_zero_right (B : LinearMap.BilinForm (ZMod 2) V) (f : V × V → ℂ)
    (c : ℂ) (p : V × V) :
    (∑ q : V × V, f q * @ite ℂ (p - q = (0, 0)) (Classical.propDecidable _) c 0 *
      modTwoSign (twistCocycle B q (p - q))) = f p * c := by
  rw [Finset.sum_eq_single p (fun q _ hq ↦ by
      simp [show p - q ≠ (0, 0) from fun h ↦ hq (sub_eq_zero.mp h).symm])
    (fun h ↦ absurd (Finset.mem_univ _) h), sub_self,
    show (0 : V × V) = ((0 : V), (0 : V)) from rfl]
  simp

instance instSymTFTTwistAlgebraRing : Ring (SymTFTTwistAlgebra B) where
  zero := ⟨fun _ ↦ 0⟩
  add f g := ⟨fun p ↦ f.toFun p + g.toFun p⟩
  neg f := ⟨fun p ↦ -f.toFun p⟩
  sub f g := ⟨fun p ↦ f.toFun p - g.toFun p⟩
  one := ⟨fun p ↦ @ite ℂ (p = (0, 0)) (Classical.propDecidable _) 1 0⟩
  mul f g := ⟨fun p ↦ ∑ q : V × V,
    f.toFun q * g.toFun (p - q) * modTwoSign (twistCocycle B q (p - q))⟩
  add_assoc _ _ _ := by ext p; exact add_assoc _ _ _
  zero_add _ := by ext p; exact zero_add _
  add_zero _ := by ext p; exact add_zero _
  neg_add_cancel _ := by ext p; exact neg_add_cancel _
  add_comm _ _ := by ext p; exact add_comm _ _
  sub_eq_add_neg _ _ := by ext p; exact sub_eq_add_neg _ _
  nsmul n f := ⟨fun p ↦ (n : ℂ) * f.toFun p⟩
  nsmul_zero f := by ext p; change ((0 : ℕ) : ℂ) * f.toFun p = 0; simp
  nsmul_succ n f := by
    ext p; change ((n + 1 : ℕ) : ℂ) * f.toFun p = (n : ℂ) * f.toFun p + f.toFun p
    push_cast; ring
  zsmul z f := ⟨fun p ↦ (z : ℂ) * f.toFun p⟩
  zsmul_zero' f := by ext p; change ((0 : ℤ) : ℂ) * f.toFun p = 0; simp
  zsmul_succ' n f := by
    ext p; change ((n.succ : ℤ) : ℂ) * f.toFun p = ((n : ℤ) : ℂ) * f.toFun p + f.toFun p
    push_cast; ring
  zsmul_neg' n f := by
    ext p; change ((Int.negSucc n : ℤ) : ℂ) * f.toFun p = -(((n.succ : ℤ) : ℂ) * f.toFun p)
    rw [Int.negSucc_eq]; push_cast; ring
  zero_mul _ := by ext p; exact Finset.sum_eq_zero fun _ _ ↦ show (0 : ℂ) * _ * _ = 0 by simp
  mul_zero _ := by ext p; exact Finset.sum_eq_zero fun _ _ ↦ show _ * (0 : ℂ) * _ = 0 by simp
  one_mul f := by ext p; exact (sum_ite_zero_left B 1 f.toFun p).trans (one_mul _)
  mul_one f := by ext p; exact (sum_ite_zero_right B f.toFun 1 p).trans (mul_one _)
  left_distrib f g h := by
    ext p; change (∑ q : V × V, f.toFun q * (g.toFun (p - q) + h.toFun (p - q)) * _) =
      (∑ q, f.toFun q * g.toFun (p - q) * _) + (∑ q, f.toFun q * h.toFun (p - q) * _)
    simp only [mul_add, add_mul, Finset.sum_add_distrib]
  right_distrib f g h := by
    ext p; change (∑ q : V × V, (f.toFun q + g.toFun q) * h.toFun (p - q) * _) =
      (∑ q, f.toFun q * h.toFun (p - q) * _) + (∑ q, g.toFun q * h.toFun (p - q) * _)
    simp only [add_mul, Finset.sum_add_distrib]
  mul_assoc f g h := by
    let m (x y : SymTFTTwistAlgebra B) : SymTFTTwistAlgebra B := ⟨fun p ↦ ∑ q : V × V,
      x.toFun q * y.toFun (p - q) * modTwoSign (twistCocycle B q (p - q))⟩
    change m (m f g) h = m f (m g h); ext p
    have hL : (m (m f g) h).toFun p = ∑ q : V × V, ∑ r : V × V, f.toFun r * g.toFun (q - r) *
        h.toFun (p - q) * (modTwoSign (twistCocycle B r (q - r)) *
          modTwoSign (twistCocycle B q (p - q))) := by
      simp only [m, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    have hR : (m f (m g h)).toFun p = ∑ r : V × V, ∑ s : V × V, f.toFun r * g.toFun s *
        h.toFun (p - r - s) * (modTwoSign (twistCocycle B s (p - r - s)) *
          modTwoSign (twistCocycle B r (p - r))) := by
      simp only [m, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hL, hR, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Fintype.sum_equiv (Equiv.subRight r) _ _ fun q ↦ ?_
    have hc : twistCocycle B r (q - r) + twistCocycle B (r + (q - r)) (p - r - (q - r)) =
        twistCocycle B (q - r) (p - r - (q - r)) +
          twistCocycle B r ((q - r) + (p - r - (q - r))) := by
      simp only [map_add, LinearMap.add_apply]; ring
    rw [add_comm r (q - r), sub_add_cancel, add_sub_cancel] at hc
    rw [show p - q = p - r - (q - r) by rw [sub_sub, add_comm r (q - r), sub_add_cancel]]
    simp only [Equiv.subRight_apply, ← modTwoSign_add, hc]

/-- Standard `Algebra ℂ` instance on `SymTFTTwistAlgebra B`. -/
instance instSymTFTTwistAlgebra : Algebra ℂ (SymTFTTwistAlgebra B) where
  smul c f := ⟨fun p ↦ c * f.toFun p⟩
  algebraMap :=
    { toFun := fun c ↦ ⟨fun p ↦ @ite ℂ (p = (0, 0)) (Classical.propDecidable _) c 0⟩
      map_one' := rfl
      map_zero' := by
        ext p; change @ite ℂ (p = (0, 0)) (Classical.propDecidable _) (0 : ℂ) 0 = 0; simp
      map_add' c₁ c₂ := by
        ext p; change @ite ℂ (p = (0, 0)) (Classical.propDecidable _) (c₁ + c₂) 0 =
          @ite ℂ (p = (0, 0)) (Classical.propDecidable _) c₁ 0 +
          @ite ℂ (p = (0, 0)) (Classical.propDecidable _) c₂ 0
        by_cases hp : p = (0, 0) <;> simp [hp]
      map_mul' c₁ c₂ := by
        ext p
        change @ite ℂ (p = (0, 0)) (Classical.propDecidable _) (c₁ * c₂) 0 =
          ∑ q : V × V, @ite ℂ (q = (0, 0)) (Classical.propDecidable _) c₁ 0 *
            @ite ℂ (p - q = (0, 0)) (Classical.propDecidable _) c₂ 0 *
            modTwoSign (twistCocycle B q (p - q))
        rw [sum_ite_zero_left B c₁
          (fun q ↦ @ite ℂ (q = (0, 0)) (Classical.propDecidable _) c₂ 0) p]
        by_cases hp : p = (0, 0) <;> simp [hp] }
  commutes' c x := by
    ext p; exact (sum_ite_zero_left B c x.toFun p).trans
      ((mul_comm _ _).trans (sum_ite_zero_right B x.toFun c p).symm)
  smul_def' c x := by
    ext p
    change c * x.toFun p = ∑ q : V × V,
      @ite ℂ (q = (0, 0)) (Classical.propDecidable _) c 0 * x.toFun (p - q) *
        modTwoSign (twistCocycle B q (p - q))
    exact (sum_ite_zero_left B c x.toFun p).symm

@[simp] theorem symTFTTwistAlgebra_add_toFun (f g : SymTFTTwistAlgebra B) (p : V × V) :
    (f + g).toFun p = f.toFun p + g.toFun p := rfl
@[simp] theorem symTFTTwistAlgebra_neg_toFun (f : SymTFTTwistAlgebra B) (p : V × V) :
    (-f).toFun p = -f.toFun p := rfl
@[simp] theorem symTFTTwistAlgebra_sub_toFun (f g : SymTFTTwistAlgebra B) (p : V × V) :
    (f - g).toFun p = f.toFun p - g.toFun p := rfl
@[simp] theorem symTFTTwistAlgebra_smul_toFun (c : ℂ) (f : SymTFTTwistAlgebra B) (p : V × V) :
    (c • f).toFun p = c * f.toFun p := rfl
@[simp] theorem symTFTTwistAlgebra_zero_toFun (p : V × V) :
    (0 : SymTFTTwistAlgebra B).toFun p = 0 := rfl
@[simp] theorem symTFTTwistAlgebra_one_toFun_zero :
    (1 : SymTFTTwistAlgebra B).toFun (0, 0) = 1 := by
  change @ite ℂ (((0 : V), (0 : V)) = (0, 0)) (Classical.propDecidable _) 1 0 = 1; simp
@[simp] theorem symTFTTwistAlgebra_one_toFun_of_ne {p : V × V} (hp : p ≠ (0, 0)) :
    (1 : SymTFTTwistAlgebra B).toFun p = 0 := by
  change @ite ℂ (p = (0, 0)) (Classical.propDecidable _) 1 0 = 0; simp [hp]
@[simp] theorem symTFTTwistAlgebra_mul_toFun (f g : SymTFTTwistAlgebra B) (p : V × V) :
    (f * g).toFun p =
      ∑ q : V × V, f.toFun q * g.toFun (p - q) * modTwoSign (twistCocycle B q (p - q)) := rfl

private lemma sum_toFun_alg {α : Type*} (s : Finset α) (g : α → SymTFTTwistAlgebra B)
    (p : V × V) : (∑ a ∈ s, g a).toFun p = ∑ a ∈ s, (g a).toFun p := by
  classical
  induction s using Finset.induction_on with | empty => simp | insert _ _ ha ih => simp [ha, ih]

/-- Basis operator labeled by `p ∈ V × V` in `SymTFTTwistAlgebra B`. -/
@[expose] def twistBasis (B : LinearMap.BilinForm (ZMod 2) V) (p : V × V) :
    SymTFTTwistAlgebra B := ⟨fun q ↦ @ite ℂ (p = q) (Classical.propDecidable _) 1 0⟩

@[simp] theorem twistBasis_toFun_self (B : LinearMap.BilinForm (ZMod 2) V) (p : V × V) :
    (twistBasis B p).toFun p = 1 := by simp [twistBasis]
@[simp] theorem twistBasis_toFun_of_ne (B : LinearMap.BilinForm (ZMod 2) V)
    {p q : V × V} (hpq : p ≠ q) : (twistBasis B p).toFun q = 0 := by simp [twistBasis, hpq]

/-- Basis evaluation formula in terms of `ite` with an arbitrary decidability instance. -/
theorem twistBasis_toFun_ite (B : LinearMap.BilinForm (ZMod 2) V) [DecidableEq (V × V)]
    (p q : V × V) : (twistBasis B p).toFun q = if p = q then 1 else 0 := by
  by_cases h : p = q <;> simp [h]

@[simp] theorem twistBasis_zero (B : LinearMap.BilinForm (ZMod 2) V) :
    twistBasis B (0, 0) = 1 := by
  classical
  ext q; by_cases h : q = (0, 0) <;> simp [h, Ne.symm]

/-- Product of two basis elements in `SymTFTTwistAlgebra B`. -/
theorem twistBasis_mul (B : LinearMap.BilinForm (ZMod 2) V) (p₁ p₂ : V × V) :
    twistBasis B p₁ * twistBasis B p₂ =
      modTwoSign (twistCocycle B p₁ p₂) • twistBasis B (p₁ + p₂) := by
  classical
  ext r; simp only [symTFTTwistAlgebra_mul_toFun, symTFTTwistAlgebra_smul_toFun]
  rw [Finset.sum_eq_single p₁ (fun q _ hq ↦ by simp [hq.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]
  rcases eq_or_ne (p₁ + p₂) r with rfl | hr
  · simp
  · simp [hr, show p₂ ≠ r - p₁ from fun h ↦ hr (by rw [h, add_sub_cancel])]

/-- The 3-surface operator $D_3^{(I)}(M_3) \in \mathrm{SymTFTTwistAlgebra}\ B$ for
$I \in \{S, C, V\}$ and $M_3 \in V$ (eq. (4.29)). -/
@[expose] def twistSurfaceOp (B : LinearMap.BilinForm (ZMod 2) V) (I : TrialityLabel) (x : V) :
    SymTFTTwistAlgebra B := twistBasis B (twistCoord I x)

@[simp] theorem twistSurfaceOp_zero (B : LinearMap.BilinForm (ZMod 2) V) (I : TrialityLabel) :
    twistSurfaceOp B I 0 = 1 := by cases I <;> simp [twistSurfaceOp]

/-- Quantum-torus product $D_3^{(I)}(x) D_3^{(I)}(y) = (-1)^{B(x,y)} D_3^{(I)}(x + y)$
(eq. (4.32)). -/
theorem twistSurfaceOp_mul_self_label {B : LinearMap.BilinForm (ZMod 2) V}
    (I : TrialityLabel) (x y : V) :
    twistSurfaceOp B I x * twistSurfaceOp B I y =
      modTwoSign (B x y) • twistSurfaceOp B I (x + y) := by
  cases I <;> simp [twistSurfaceOp, twistBasis_mul, zmod2_add_self]

@[simp] theorem twistSurfaceOp_sq {B : LinearMap.BilinForm (ZMod 2) V} (hAlt : B.IsAlt)
    (I : TrialityLabel) (x : V) : twistSurfaceOp B I x * twistSurfaceOp B I x = 1 := by
  rw [twistSurfaceOp_mul_self_label, hAlt x, modTwoSign_zero, one_smul, module_zmod2_add_self,
    twistSurfaceOp_zero]

/-- Braiding commutation $D_3^{(I)}(x) D_3^{(J)}(y) = (-1)^{B(x,y)} D_3^{(J)}(y) D_3^{(I)}(x)$
for $I \neq J$ (eq. (4.31)). -/
theorem twistSurfaceOp_comm_of_ne {B : LinearMap.BilinForm (ZMod 2) V} (hAlt : B.IsAlt)
    {I J : TrialityLabel} (hIJ : I ≠ J) (x y : V) :
    twistSurfaceOp B I x * twistSurfaceOp B J y =
      modTwoSign (B x y) • (twistSurfaceOp B J y * twistSurfaceOp B I x) := by
  have hSymm := isSymm_of_isAlt_zmod2 hAlt
  cases I <;> cases J <;> first | exact absurd rfl hIJ | simp [twistSurfaceOp, twistCoord,
    twistBasis_mul, hSymm.eq y x, zmod2_add_self, add_comm x y, smul_smul, modTwoSign_mul_self]

/-- Group-law fusion $D_3^{(I)}(x) D_3^{(J)}(x) = D_3^{(K)}(x)$ for distinct $I, J, K$
(eq. (4.30)). -/
theorem twistSurfaceOp_mul_of_ne {B : LinearMap.BilinForm (ZMod 2) V} (hAlt : B.IsAlt)
    {I J K : TrialityLabel} (hIJ : I ≠ J) (hIK : I ≠ K) (hJK : J ≠ K) (x : V) :
    twistSurfaceOp B I x * twistSurfaceOp B J x = twistSurfaceOp B K x := by
  cases I <;> cases J <;> cases K <;> first
    | exact absurd rfl hIJ | exact absurd rfl hIK | exact absurd rfl hJK
    | simp [twistSurfaceOp, twistBasis_mul, hAlt x, module_zmod2_add_self]

/-- Triple fusion $D_3^{(S)}(x) D_3^{(C)}(x) D_3^{(V)}(x) = 1$ (eq. (4.30)). -/
theorem twistSurfaceOp_S_C_V {B : LinearMap.BilinForm (ZMod 2) V} (hAlt : B.IsAlt) (x : V) :
    twistSurfaceOp B .S x * twistSurfaceOp B .C x * twistSurfaceOp B .V x = 1 := by
  rw [twistSurfaceOp_mul_of_ne hAlt (K := .V) (by decide) (by decide) (by decide),
    twistSurfaceOp_sq hAlt .V x]

end AlgebraInst
section SplitSixManifold
section ProdBilinDef
variable {V₀ V₁ : Type*} [AddCommGroup V₀] [Module (ZMod 2) V₀]
  [AddCommGroup V₁] [Module (ZMod 2) V₁]
  (B₀ : LinearMap.BilinForm (ZMod 2) V₀) (B₁ : LinearMap.BilinForm (ZMod 2) V₁)

/-- Orthogonal sum of intersection forms on $H_3(M_6^{\ge 0}; \mathbb{Z}_2) \cong
H_3(M_6^{[0,\epsilon]}; \mathbb{Z}_2) \oplus H_3(M_6^{\ge \epsilon}; \mathbb{Z}_2)$. -/
@[expose] def prodBilin : LinearMap.BilinForm (ZMod 2) (V₀ × V₁) :=
  LinearMap.mk₂ (ZMod 2) (fun x y ↦ B₀ x.1 y.1 + B₁ x.2 y.2)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)

@[simp] theorem prodBilin_apply (x y : V₀ × V₁) : prodBilin B₀ B₁ x y = B₀ x.1 y.1 + B₁ x.2 y.2 :=
  rfl
theorem prodBilin_isAlt (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt) : (prodBilin B₀ B₁).IsAlt := fun x ↦ by
  simp [h₀ x.1, h₁ x.2]
end ProdBilinDef
variable {V₀ V₁ : Type*} [AddCommGroup V₀] [Module (ZMod 2) V₀] [Fintype V₀]
  [AddCommGroup V₁] [Module (ZMod 2) V₁] [Fintype V₁]
  (B₀ : LinearMap.BilinForm (ZMod 2) V₀) (B₁ : LinearMap.BilinForm (ZMod 2) V₁)

/-- Full duality twist defect $D_6^{(I)}(M_6^{\ge 0}, M_{5|0})$ on `V₀ × V₁` (eq. (4.54)). -/
@[expose] def dualityTwistD6 (N : ℂ) (I : TrialityLabel) : SymTFTTwistAlgebra (prodBilin B₀ B₁) :=
  N • ∑ p : V₀ × V₁, twistSurfaceOp (prodBilin B₀ B₁) I p

/-- Collar restriction of $D_6^{(I)}$ on $M_6^{[0,\epsilon]}$, giving
$\mathcal{C}_5^{\mathbb{Z}_2^{(I)}}(M_5)$ (eq. (4.56)). -/
@[expose] def dualityTwistD6Collar (N₀ : ℂ) (I : TrialityLabel) :
    SymTFTTwistAlgebra (prodBilin B₀ B₁) :=
  N₀ • ∑ x₀ : V₀, twistSurfaceOp (prodBilin B₀ B₁) I (x₀, 0)

/-- Condensation defect $\mathcal{C}_5^{\mathbb{Z}_2^{(I)}}(M_5)$ (eq. (4.56)). -/
abbrev condensationDefect5 (N₀ : ℂ) (I : TrialityLabel) : SymTFTTwistAlgebra (prodBilin B₀ B₁) :=
  dualityTwistD6Collar B₀ B₁ N₀ I

/-- Shifted duality twist defect $D_6^{(I)}(M_6^{\ge \epsilon}, M_{5|\epsilon})$ on `V₁`. -/
@[expose] def dualityTwistD6Tail (N₁ : ℂ) (I : TrialityLabel) :
    SymTFTTwistAlgebra (prodBilin B₀ B₁) :=
  N₁ • ∑ x₁ : V₁, twistSurfaceOp (prodBilin B₀ B₁) I (0, x₁)

/-- Parametrized triality twist defect $N^2 \sum D_3^{(I)} D_3^{(J)}$ on `V₀ × V₁`. -/
@[expose] def trialityTwistT6Pair (N : ℂ) (I J : TrialityLabel) :
    SymTFTTwistAlgebra (prodBilin B₀ B₁) :=
  (N ^ 2) • ∑ p : V₀ × V₁, ∑ q : V₀ × V₁,
    twistSurfaceOp (prodBilin B₀ B₁) I p * twistSurfaceOp (prodBilin B₀ B₁) J q

/-- Collar triality defect $N_0^2 \sum D_3^{(I)} D_3^{(J)}$ on $M_6^{[0,\epsilon]}$ (`(4.58)`). -/
@[expose] def trialityTwistT6PairCollar (N₀ : ℂ) (I J : TrialityLabel) :
    SymTFTTwistAlgebra (prodBilin B₀ B₁) :=
  (N₀ ^ 2) • ∑ x₀ : V₀, ∑ y₀ : V₀,
    twistSurfaceOp (prodBilin B₀ B₁) I (x₀, 0) * twistSurfaceOp (prodBilin B₀ B₁) J (y₀, 0)

/-- Condensation defect $\mathcal{C}_5^{\mathbb{Z}_2^{(I)} \times \mathbb{Z}_2^{(J)}}(M_5)$
(`(4.58)`). -/
abbrev condensationDefect5Pair (N₀ : ℂ) (I J : TrialityLabel) :
    SymTFTTwistAlgebra (prodBilin B₀ B₁) := trialityTwistT6PairCollar B₀ B₁ N₀ I J

/-- Shifted triality defect on $M_6^{\ge \epsilon}$. -/
@[expose] def trialityTwistT6PairTail (N₁ : ℂ) (I J : TrialityLabel) :
    SymTFTTwistAlgebra (prodBilin B₀ B₁) :=
  (N₁ ^ 2) • ∑ x₁ : V₁, ∑ y₁ : V₁,
    twistSurfaceOp (prodBilin B₀ B₁) I (0, x₁) * twistSurfaceOp (prodBilin B₀ B₁) J (0, y₁)

/-- $T_6(M_6^{\ge 0}, M_{5|0})$ (`I = S, J = C`, eq. (4.57)). -/
@[expose] def trialityTwistT6 (N : ℂ) : SymTFTTwistAlgebra (prodBilin B₀ B₁) :=
  trialityTwistT6Pair B₀ B₁ N .S .C
/-- $\overline{T}_6(M_6^{\ge 0}, M_{5|0})$ (`I = C, J = S`, eq. (4.57)). -/
@[expose] def trialityTwistT6Bar (N : ℂ) : SymTFTTwistAlgebra (prodBilin B₀ B₁) :=
  trialityTwistT6Pair B₀ B₁ N .C .S
/-- Collar $T_6$ on $M_6^{[0,\epsilon]}$. -/
@[expose] def trialityTwistT6Collar (N₀ : ℂ) : SymTFTTwistAlgebra (prodBilin B₀ B₁) :=
  trialityTwistT6PairCollar B₀ B₁ N₀ .S .C
/-- Collar $\overline{T}_6$ on $M_6^{[0,\epsilon]}$. -/
@[expose] def trialityTwistT6BarCollar (N₀ : ℂ) : SymTFTTwistAlgebra (prodBilin B₀ B₁) :=
  trialityTwistT6PairCollar B₀ B₁ N₀ .C .S
/-- Shifted $T_6$ on $M_6^{\ge \epsilon}$. -/
@[expose] def trialityTwistT6Tail (N₁ : ℂ) : SymTFTTwistAlgebra (prodBilin B₀ B₁) :=
  trialityTwistT6PairTail B₀ B₁ N₁ .S .C
/-- Shifted $\overline{T}_6$ on $M_6^{\ge \epsilon}$. -/
@[expose] def trialityTwistT6BarTail (N₁ : ℂ) : SymTFTTwistAlgebra (prodBilin B₀ B₁) :=
  trialityTwistT6PairTail B₀ B₁ N₁ .C .S

section SplitFusions
variable {B₀ : LinearMap.BilinForm (ZMod 2) V₀} {B₁ : LinearMap.BilinForm (ZMod 2) V₁}
private lemma twistSurfaceOp_prod_split (I : TrialityLabel) (x₀ : V₀) (x₁ : V₁) :
    twistSurfaceOp (prodBilin B₀ B₁) I (x₀, x₁) =
      twistSurfaceOp (prodBilin B₀ B₁) I (x₀, 0) *
        twistSurfaceOp (prodBilin B₀ B₁) I (0, x₁) := by
  rw [show (x₀, x₁) = (x₀, (0 : V₁)) + ((0 : V₀), x₁) by simp,
    ← one_smul ℂ (twistSurfaceOp (prodBilin B₀ B₁) I ((x₀, 0) + (0, x₁))), ← modTwoSign_zero,
    show (0 : ZMod 2) = prodBilin B₀ B₁ (x₀, 0) (0, x₁) by simp]
  exact (twistSurfaceOp_mul_self_label I (x₀, 0) (0, x₁)).symm
private lemma twistSurfaceOp_collar_tail_comm (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt)
    (I J : TrialityLabel) (x₀ : V₀) (x₁ : V₁) :
    twistSurfaceOp (prodBilin B₀ B₁) I (x₀, 0) * twistSurfaceOp (prodBilin B₀ B₁) J (0, x₁) =
      twistSurfaceOp (prodBilin B₀ B₁) J (0, x₁) *
        twistSurfaceOp (prodBilin B₀ B₁) I (x₀, 0) := by
  by_cases hIJ : I = J
  · subst hIJ; simp_rw [twistSurfaceOp_mul_self_label]; rw [add_comm (x₀, (0 : V₁))]; simp
  · rw [twistSurfaceOp_comm_of_ne (prodBilin_isAlt B₀ B₁ h₀ h₁) hIJ]; simp

theorem dualityTwistD6_eq_collar_mul_tail (N₀ N₁ : ℂ) (I : TrialityLabel) :
    dualityTwistD6 B₀ B₁ (N₀ * N₁) I =
      dualityTwistD6Collar B₀ B₁ N₀ I * dualityTwistD6Tail B₀ B₁ N₁ I := by
  dsimp [dualityTwistD6, dualityTwistD6Collar, dualityTwistD6Tail]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, Fintype.sum_prod_type]
  congr 1; simp only [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x₀ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦
    twistSurfaceOp_prod_split I x₀ x₁

theorem trialityTwistT6Pair_eq_collar_mul_tail (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt)
    (N₀ N₁ : ℂ) (I J : TrialityLabel) :
    trialityTwistT6Pair B₀ B₁ (N₀ * N₁) I J =
      trialityTwistT6PairCollar B₀ B₁ N₀ I J * trialityTwistT6PairTail B₀ B₁ N₁ I J := by
  dsimp [trialityTwistT6Pair, trialityTwistT6PairCollar, trialityTwistT6PairTail]
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    show (N₀ * N₁) ^ 2 = N₀ ^ 2 * N₁ ^ 2 by ring]
  congr 1; simp only [Fintype.sum_prod_type, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y₀ _ ↦ Finset.sum_congr rfl fun x₁ _ ↦
    Finset.sum_congr rfl fun y₁ _ ↦ ?_
  rw [twistSurfaceOp_prod_split I x₀ x₁, twistSurfaceOp_prod_split J y₀ y₁, mul_assoc,
    ← mul_assoc (twistSurfaceOp _ I (0, x₁)), ← twistSurfaceOp_collar_tail_comm h₀ h₁ J I y₀ x₁]
  simp only [mul_assoc]
private lemma sum_prodBilin_pair_cyclic {W : Type*} [AddCommGroup W] [Module (ZMod 2) W]
    [Fintype W] (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt) (f : W →ₗ[ZMod 2] V₀ × V₁)
    {I J K : TrialityLabel} (hIJ : I ≠ J) (hIK : I ≠ K) (hJK : J ≠ K) :
    (∑ x : W, ∑ y : W,
        twistSurfaceOp (prodBilin B₀ B₁) I (f x) * twistSurfaceOp (prodBilin B₀ B₁) J (f y)) =
      ∑ x : W, ∑ y : W,
        twistSurfaceOp (prodBilin B₀ B₁) J (f x) * twistSurfaceOp (prodBilin B₀ B₁) K (f y) := by
  have hAlt := prodBilin_isAlt B₀ B₁ h₀ h₁
  rw [Finset.sum_comm (s := Finset.univ) (f := fun x y ↦ twistSurfaceOp _ J (f x) * _)]
  refine Finset.sum_congr rfl fun x _ ↦
    (Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y ↦ ?_).symm
  simp only [Equiv.coe_addLeft, map_add]
  have h2 : twistSurfaceOp (prodBilin B₀ B₁) J (f x + f y) =
      modTwoSign (prodBilin B₀ B₁ (f x) (f y)) • (twistSurfaceOp (prodBilin B₀ B₁) J (f x) *
        twistSurfaceOp (prodBilin B₀ B₁) J (f y)) := by
    rw [twistSurfaceOp_mul_self_label, smul_smul, modTwoSign_mul_self, one_smul]
  rw [h2, Algebra.mul_smul_comm, ← mul_assoc, twistSurfaceOp_mul_of_ne hAlt hIJ hIK hJK (f x),
    twistSurfaceOp_comm_of_ne hAlt hJK.symm (f x) (f y), smul_smul, modTwoSign_mul_self, one_smul]

/-- Cyclic invariance of $T_6, \overline{T}_6$ on $M_6^{\ge \epsilon}$:
`(I, J) = (J, K)` (`(4.38)`). -/
theorem trialityTwistT6PairTail_cyclic (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt)
    (N₁ : ℂ) {I J K : TrialityLabel} (hIJ : I ≠ J) (hIK : I ≠ K) (hJK : J ≠ K) :
    trialityTwistT6PairTail B₀ B₁ N₁ I J = trialityTwistT6PairTail B₀ B₁ N₁ J K :=
  congrArg (N₁ ^ 2 • ·) <|
    sum_prodBilin_pair_cyclic h₀ h₁ (LinearMap.inr (ZMod 2) V₀ V₁) hIJ hIK hJK

/-- Cyclic invariance of $T_6, \overline{T}_6$ on the collar $M_6^{[0,\epsilon]}$. -/
theorem trialityTwistT6PairCollar_cyclic (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt)
    (N₀ : ℂ) {I J K : TrialityLabel} (hIJ : I ≠ J) (hIK : I ≠ K) (hJK : J ≠ K) :
    trialityTwistT6PairCollar B₀ B₁ N₀ I J = trialityTwistT6PairCollar B₀ B₁ N₀ J K :=
  congrArg (N₀ ^ 2 • ·) <|
    sum_prodBilin_pair_cyclic h₀ h₁ (LinearMap.inl (ZMod 2) V₀ V₁) hIJ hIK hJK

/-- Cyclic invariance of full $T_6, \overline{T}_6$ on $M_6^{\ge 0}$. -/
theorem trialityTwistT6Pair_cyclic (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt)
    (N : ℂ) {I J K : TrialityLabel} (hIJ : I ≠ J) (hIK : I ≠ K) (hJK : J ≠ K) :
    trialityTwistT6Pair B₀ B₁ N I J = trialityTwistT6Pair B₀ B₁ N J K :=
  congrArg (N ^ 2 • ·) <| sum_prodBilin_pair_cyclic h₀ h₁ LinearMap.id hIJ hIK hJK
private noncomputable def sumTailOp (B₀ : LinearMap.BilinForm (ZMod 2) V₀)
    (B₁ : LinearMap.BilinForm (ZMod 2) V₁) (I : TrialityLabel) :
    SymTFTTwistAlgebra (prodBilin B₀ B₁) := ∑ x : V₁, twistSurfaceOp (prodBilin B₀ B₁) I (0, x)
private lemma pairTail_eq_smul_sumTailOp (N₁ : ℂ) (I J : TrialityLabel) :
    trialityTwistT6PairTail B₀ B₁ N₁ I J =
      (N₁ ^ 2) • (sumTailOp B₀ B₁ I * sumTailOp B₀ B₁ J) := by
  dsimp [trialityTwistT6PairTail, sumTailOp]; simp only [Finset.sum_mul]; simp_rw [Finset.mul_sum]
private lemma sumTailOp_mul_self (h₁ : B₁.IsAlt) (hB₁ : B₁.Nondegenerate) (I : TrialityLabel) :
    sumTailOp B₀ B₁ I * sumTailOp B₀ B₁ I =
      (Fintype.card V₁ : ℂ) • (1 : SymTFTTwistAlgebra (prodBilin B₀ B₁)) := by
  classical
  dsimp [sumTailOp]; simp only [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have h1 : ∀ x : V₁, ∑ y : V₁,
      twistSurfaceOp (prodBilin B₀ B₁) I (0, x) * twistSurfaceOp (prodBilin B₀ B₁) I (0, y) =
      ∑ z : V₁, modTwoSign (B₁ z x) • twistSurfaceOp (prodBilin B₀ B₁) I (0, z) := fun x ↦
    Fintype.sum_equiv (Equiv.addLeft x) _ _ fun y ↦ by
      rw [Equiv.coe_addLeft, twistSurfaceOp_mul_self_label I (0, x) (0, y)]
      simp only [prodBilin_apply, map_zero, add_zero, zero_add, Prod.mk_add_mk, map_add,
        LinearMap.add_apply, h₁ x, (isSymm_of_isAlt_zmod2 h₁).eq x y]
  simp_rw [h1]; rw [Finset.sum_comm]; simp_rw [← Finset.sum_smul]
  simp only [sum_modTwoSign_bilin_eq_ite hB₁, ite_smul, zero_smul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  rw [show ((0 : V₀), (0 : V₁)) = (0 : V₀ × V₁) from rfl, twistSurfaceOp_zero]
private lemma sumTailOp_pair_cyclic (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt)
    {I J K : TrialityLabel} (hIJ : I ≠ J) (hIK : I ≠ K) (hJK : J ≠ K) :
    sumTailOp B₀ B₁ I * sumTailOp B₀ B₁ J = sumTailOp B₀ B₁ J * sumTailOp B₀ B₁ K := by
  dsimp [sumTailOp]; simp only [Finset.sum_mul]; simp_rw [Finset.mul_sum]
  exact sum_prodBilin_pair_cyclic h₀ h₁ (LinearMap.inr (ZMod 2) V₀ V₁) hIJ hIK hJK
private lemma d6Tail_mul_pairTail (h₁ : B₁.IsAlt) (hB₁ : B₁.Nondegenerate) (N₁ : ℂ)
    (I J : TrialityLabel) :
    dualityTwistD6Tail B₀ B₁ N₁ J * trialityTwistT6PairTail B₀ B₁ N₁ J I =
      (N₁ ^ 2 * (Fintype.card V₁ : ℂ)) • dualityTwistD6Tail B₀ B₁ N₁ I := by
  rw [pairTail_eq_smul_sumTailOp]; change (N₁ • sumTailOp _ B₁ J) * _ = _ • (N₁ • _)
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, ← mul_assoc, sumTailOp_mul_self h₁ hB₁ J,
    Algebra.smul_mul_assoc, one_mul, smul_smul, smul_smul, smul_smul]; congr 1; ring
private lemma pairTail_mul_d6Tail (h₁ : B₁.IsAlt) (hB₁ : B₁.Nondegenerate) (N₁ : ℂ)
    (I J : TrialityLabel) :
    trialityTwistT6PairTail B₀ B₁ N₁ I J * dualityTwistD6Tail B₀ B₁ N₁ J =
      (N₁ ^ 2 * (Fintype.card V₁ : ℂ)) • dualityTwistD6Tail B₀ B₁ N₁ I := by
  rw [pairTail_eq_smul_sumTailOp]; change _ * (N₁ • sumTailOp B₀ B₁ J) = _ • (N₁ • _)
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, mul_assoc, sumTailOp_mul_self h₁ hB₁ J,
    Algebra.mul_smul_comm, mul_one, smul_smul, smul_smul, smul_smul]; congr 1; ring

/-- Duality twist fusion $D_6^{(I)} \otimes D_6^{(I)} = (N_1^2 |V_1|) \cdot
\mathcal{C}_5^{\mathbb{Z}_2^{(I)}}$ (eq. (4.55)). -/
theorem dualityTwistD6_full_mul_tail (h₁ : B₁.IsAlt) (hB₁ : B₁.Nondegenerate) (N₀ N₁ : ℂ)
    (I : TrialityLabel) :
    dualityTwistD6 B₀ B₁ (N₀ * N₁) I * dualityTwistD6Tail B₀ B₁ N₁ I =
      (N₁ ^ 2 * (Fintype.card V₁ : ℂ)) • condensationDefect5 B₀ B₁ N₀ I := by
  rw [dualityTwistD6_eq_collar_mul_tail, mul_assoc, show dualityTwistD6Tail B₀ B₁ N₁ I *
      dualityTwistD6Tail B₀ B₁ N₁ I = (N₁ ^ 2 * (Fintype.card V₁ : ℂ)) •
        (1 : SymTFTTwistAlgebra (prodBilin B₀ B₁)) from by
    change (N₁ • sumTailOp _ B₁ I) * (N₁ • sumTailOp _ B₁ I) = _
    rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, sumTailOp_mul_self h₁ hB₁,
      smul_smul]; congr 1; ring, Algebra.mul_smul_comm, mul_one]

private lemma t6Pair_full_mul_rev_tail (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt)
    (hB₁ : B₁.Nondegenerate) (N₀ N₁ : ℂ) (I J : TrialityLabel) :
    trialityTwistT6Pair B₀ B₁ (N₀ * N₁) I J * trialityTwistT6PairTail B₀ B₁ N₁ J I =
      ((N₁ ^ 2 * (Fintype.card V₁ : ℂ)) ^ 2) • condensationDefect5Pair B₀ B₁ N₀ I J := by
  rw [trialityTwistT6Pair_eq_collar_mul_tail h₀ h₁, mul_assoc,
    show trialityTwistT6PairTail B₀ B₁ N₁ I J * trialityTwistT6PairTail B₀ B₁ N₁ J I =
      ((N₁ ^ 2 * (Fintype.card V₁ : ℂ)) ^ 2) • (1 : SymTFTTwistAlgebra _) from by
    simp_rw [pairTail_eq_smul_sumTailOp, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
      ← mul_assoc]
    rw [mul_assoc (sumTailOp B₀ B₁ I), sumTailOp_mul_self h₁ hB₁ J, Algebra.mul_smul_comm,
      mul_one, Algebra.smul_mul_assoc, sumTailOp_mul_self h₁ hB₁ I, smul_smul, smul_smul,
      smul_smul]; congr 1; ring, Algebra.mul_smul_comm, mul_one]
private lemma t6Pair_full_mul_self_tail (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt)
    (hB₁ : B₁.Nondegenerate) (N₀ N₁ : ℂ) {I J K : TrialityLabel}
    (hIJ : I ≠ J) (hIK : I ≠ K) (hJK : J ≠ K) :
    trialityTwistT6Pair B₀ B₁ (N₀ * N₁) I J * trialityTwistT6PairTail B₀ B₁ N₁ I J =
      (N₁ ^ 2 * (Fintype.card V₁ : ℂ)) •
        (condensationDefect5Pair B₀ B₁ N₀ I J * trialityTwistT6PairTail B₀ B₁ N₁ J I) := by
  have hsq : (sumTailOp B₀ B₁ I * sumTailOp B₀ B₁ J) * (sumTailOp B₀ B₁ I * sumTailOp B₀ B₁ J) =
      (Fintype.card V₁ : ℂ) • (sumTailOp B₀ B₁ J * sumTailOp B₀ B₁ I) := by
    rw [mul_assoc (sumTailOp B₀ B₁ I), ← mul_assoc (sumTailOp B₀ B₁ J)]
    conv_lhs =>
      rw [sumTailOp_pair_cyclic (B₀ := B₀) (B₁ := B₁) h₀ h₁ hIJ.symm hJK hIK, ← mul_assoc,
        ← mul_assoc (sumTailOp B₀ B₁ I), sumTailOp_mul_self h₁ hB₁ I, Algebra.smul_mul_assoc,
        one_mul, Algebra.smul_mul_assoc,
        sumTailOp_pair_cyclic (B₀ := B₀) (B₁ := B₁) h₀ h₁ hJK.symm hIK.symm hIJ.symm]
  rw [trialityTwistT6Pair_eq_collar_mul_tail h₀ h₁, mul_assoc,
    show trialityTwistT6PairTail B₀ B₁ N₁ I J * trialityTwistT6PairTail B₀ B₁ N₁ I J =
      (N₁ ^ 2 * (Fintype.card V₁ : ℂ)) • trialityTwistT6PairTail B₀ B₁ N₁ J I from by
    simp_rw [pairTail_eq_smul_sumTailOp, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hsq,
      smul_smul]; congr 1; ring, Algebra.mul_smul_comm]

/-- Triality twist fusion $T_6 \otimes \overline{T}_6$ on $M_6^{\ge 0}$ (App. B.2, eq. (4.58)). -/
theorem trialityTwistT6_full_mul_bar_tail (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt)
    (hB₁ : B₁.Nondegenerate) (N₀ N₁ : ℂ) :
    trialityTwistT6 B₀ B₁ (N₀ * N₁) * trialityTwistT6BarTail B₀ B₁ N₁ =
      ((N₁ ^ 2 * (Fintype.card V₁ : ℂ)) ^ 2) • condensationDefect5Pair B₀ B₁ N₀ .S .C :=
  t6Pair_full_mul_rev_tail h₀ h₁ hB₁ N₀ N₁ .S .C

/-- Opposite triality twist fusion $\overline{T}_6 \otimes T_6$ (App. B.2, eq. (4.58)). -/
theorem trialityTwistT6Bar_full_mul_t6_tail (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt)
    (hB₁ : B₁.Nondegenerate) (N₀ N₁ : ℂ) :
    trialityTwistT6Bar B₀ B₁ (N₀ * N₁) * trialityTwistT6Tail B₀ B₁ N₁ =
      ((N₁ ^ 2 * (Fintype.card V₁ : ℂ)) ^ 2) • condensationDefect5Pair B₀ B₁ N₀ .C .S :=
  t6Pair_full_mul_rev_tail h₀ h₁ hB₁ N₀ N₁ .C .S

/-- Same-orientation triality fusion $T_6 \otimes T_6 = (N_1^2 |V_1|) \cdot
\mathcal{C}_5^{\mathbb{Z}_2^{(S)} \times \mathbb{Z}_2^{(C)}} \otimes \overline{T}_6$
(App. B.2 lines 2333–2359, eq. (4.58)). -/
theorem trialityTwistT6_full_mul_self_tail (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt)
    (hB₁ : B₁.Nondegenerate) (N₀ N₁ : ℂ) :
    trialityTwistT6 B₀ B₁ (N₀ * N₁) * trialityTwistT6Tail B₀ B₁ N₁ =
      (N₁ ^ 2 * (Fintype.card V₁ : ℂ)) •
        (condensationDefect5Pair B₀ B₁ N₀ .S .C * trialityTwistT6BarTail B₀ B₁ N₁) :=
  t6Pair_full_mul_self_tail h₀ h₁ hB₁ N₀ N₁ (K := .V) (by decide) (by decide) (by decide)

/-- Opposite same-orientation triality fusion $\overline{T}_6 \otimes \overline{T}_6 =
(N_1^2 |V_1|) \cdot \mathcal{C}_5^{\mathbb{Z}_2^{(C)} \times \mathbb{Z}_2^{(S)}} \otimes T_6$
(App. B.2 lines 2360–2363, eq. (4.58)). -/
theorem trialityTwistT6Bar_full_mul_self_tail (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt)
    (hB₁ : B₁.Nondegenerate) (N₀ N₁ : ℂ) :
    trialityTwistT6Bar B₀ B₁ (N₀ * N₁) * trialityTwistT6BarTail B₀ B₁ N₁ =
      (N₁ ^ 2 * (Fintype.card V₁ : ℂ)) •
        (condensationDefect5Pair B₀ B₁ N₀ .C .S * trialityTwistT6Tail B₀ B₁ N₁) :=
  t6Pair_full_mul_self_tail h₀ h₁ hB₁ N₀ N₁ (K := .V) (by decide) (by decide) (by decide)

/-- Duality-triality fusion $D_6^{(J)} \otimes T_6^{(I,J)} = (N_1^2 |V_1|) \cdot
\mathcal{C}_5^{\mathbb{Z}_2^{(J)}} \otimes D_6^{(K)}$ for distinct $I, J, K$ (eq. (4.59)). -/
theorem dualityTwistD6_full_mul_t6_tail (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt)
    (hB₁ : B₁.Nondegenerate) (N₀ N₁ : ℂ) {I J K : TrialityLabel}
    (hIJ : I ≠ J) (hIK : I ≠ K) (hJK : J ≠ K) :
    dualityTwistD6 B₀ B₁ (N₀ * N₁) J * trialityTwistT6PairTail B₀ B₁ N₁ I J =
      (N₁ ^ 2 * (Fintype.card V₁ : ℂ)) •
        (condensationDefect5 B₀ B₁ N₀ J * dualityTwistD6Tail B₀ B₁ N₁ K) := by
  rw [dualityTwistD6_eq_collar_mul_tail, mul_assoc,
    trialityTwistT6PairTail_cyclic h₀ h₁ N₁ hIJ hIK hJK, d6Tail_mul_pairTail h₁ hB₁,
    Algebra.mul_smul_comm]

/-- Duality-anti-triality fusion $D_6^{(J)} \otimes T_6^{(J,I)} = (N_1^2 |V_1|) \cdot
\mathcal{C}_5^{\mathbb{Z}_2^{(J)}} \otimes D_6^{(I)}$ for distinct $I, J$ (eq. (4.59)). -/
theorem dualityTwistD6_full_mul_t6Bar_tail (h₁ : B₁.IsAlt)
    (hB₁ : B₁.Nondegenerate) (N₀ N₁ : ℂ) {I J : TrialityLabel} :
    dualityTwistD6 B₀ B₁ (N₀ * N₁) J * trialityTwistT6PairTail B₀ B₁ N₁ J I =
      (N₁ ^ 2 * (Fintype.card V₁ : ℂ)) •
        (condensationDefect5 B₀ B₁ N₀ J * dualityTwistD6Tail B₀ B₁ N₁ I) := by
  rw [dualityTwistD6_eq_collar_mul_tail, mul_assoc, d6Tail_mul_pairTail h₁ hB₁,
    Algebra.mul_smul_comm]

/-- Triality-duality fusion $T_6^{(I,J)} \otimes D_6^{(J)} = (N_1^2 |V_1|) \cdot
\mathcal{C}_5^{\mathbb{Z}_2^{(J)} \times \mathbb{Z}_2^{(K)}} \otimes D_6^{(I)}$ for distinct
$I, J, K$ (eq. (4.59)). -/
theorem trialityTwistT6_full_mul_duality_tail (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt)
    (hB₁ : B₁.Nondegenerate) (N₀ N₁ : ℂ) {I J K : TrialityLabel}
    (hIJ : I ≠ J) (hIK : I ≠ K) (hJK : J ≠ K) :
    trialityTwistT6Pair B₀ B₁ (N₀ * N₁) I J * dualityTwistD6Tail B₀ B₁ N₁ J =
      (N₁ ^ 2 * (Fintype.card V₁ : ℂ)) •
        (condensationDefect5Pair B₀ B₁ N₀ J K * dualityTwistD6Tail B₀ B₁ N₁ I) := by
  rw [trialityTwistT6Pair_eq_collar_mul_tail h₀ h₁, mul_assoc,
    trialityTwistT6PairCollar_cyclic h₀ h₁ N₀ hIJ hIK hJK, pairTail_mul_d6Tail h₁ hB₁,
    Algebra.mul_smul_comm]

/-- Anti-triality-duality fusion $T_6^{(J,I)} \otimes D_6^{(J)} = (N_1^2 |V_1|) \cdot
\mathcal{C}_5^{\mathbb{Z}_2^{(J)} \times \mathbb{Z}_2^{(I)}} \otimes D_6^{(K)}$ for distinct
$I, J, K$ (eq. (4.59)). -/
theorem trialityTwistT6Bar_full_mul_duality_tail (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt)
    (hB₁ : B₁.Nondegenerate) (N₀ N₁ : ℂ) {I J K : TrialityLabel}
    (hIJ : I ≠ J) (hIK : I ≠ K) (hJK : J ≠ K) :
    trialityTwistT6Pair B₀ B₁ (N₀ * N₁) J I * dualityTwistD6Tail B₀ B₁ N₁ J =
      (N₁ ^ 2 * (Fintype.card V₁ : ℂ)) •
        (condensationDefect5Pair B₀ B₁ N₀ J I * dualityTwistD6Tail B₀ B₁ N₁ K) := by
  rw [trialityTwistT6Pair_eq_collar_mul_tail h₀ h₁, mul_assoc,
    trialityTwistT6PairTail_cyclic h₀ h₁ N₁ hJK.symm hIK.symm hIJ.symm |>.symm,
    pairTail_mul_d6Tail h₁ hB₁, Algebra.mul_smul_comm]
end SplitFusions

/-- Standard hyperbolic alternating bilinear form on $\mathbb{Z}_2 \times \mathbb{Z}_2$
($B((a_1, a_2), (b_1, b_2)) = a_1 b_2 + a_2 b_1$), providing a non-vacuous witness. -/
@[expose] def hyperBilin : LinearMap.BilinForm (ZMod 2) (ZMod 2 × ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (fun a b ↦ a.1 * b.2 + a.2 * b.1)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)
    (fun _ _ _ ↦ by simp; ring) (fun _ _ _ ↦ by simp [smul_eq_mul]; ring)

@[simp] theorem hyperBilin_apply (a b : ZMod 2 × ZMod 2) :
    hyperBilin a b = a.1 * b.2 + a.2 * b.1 := rfl
theorem hyperBilin_isAlt : hyperBilin.IsAlt := fun a ↦ by
  simp only [hyperBilin_apply]; rw [mul_comm a.2 a.1]; exact zmod2_add_self (a.1 * a.2)
theorem hyperBilin_nondegenerate : hyperBilin.Nondegenerate :=
  ⟨fun _ hx ↦ Prod.ext (by simpa using hx (0, 1)) (by simpa using hx (1, 0)),
   fun _ hy ↦ Prod.ext (by simpa using hy (0, 1)) (by simpa using hy (1, 0))⟩

/-- Non-triviality witness: on the orthogonal sum of two hyperbolic $\mathbb{Z}_2$-planes,
$T_6 \neq \overline{T}_6$ ($D_3^{(S)}$ and $D_3^{(C)}$ genuinely fail to commute). -/
theorem trialityTwistT6_ne_trialityTwistT6Bar :
    trialityTwistT6 hyperBilin hyperBilin 1 ≠ trialityTwistT6Bar hyperBilin hyperBilin 1 := by
  classical
  let B := prodBilin hyperBilin hyperBilin
  let u : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) := ((1, 0), (0, 0))
  let v : (ZMod 2 × ZMod 2) × (ZMod 2 × ZMod 2) := ((0, 1), (0, 0))
  have hev1 : ∀ p q, (twistSurfaceOp B .S p * twistSurfaceOp B .C q).toFun (u, v) =
      if (p, q) = (u, v) then (1 : ℂ) else 0 := fun _ _ ↦ by
    simp [twistSurfaceOp, twistBasis_mul, twistBasis_toFun_ite]
  have hev2 : ∀ p q, (twistSurfaceOp B .C p * twistSurfaceOp B .S q).toFun (u, v) =
      modTwoSign (B p q) * if (q, p) = (u, v) then 1 else 0 := fun _ _ ↦ by
    simp [twistSurfaceOp, twistBasis_mul, twistBasis_toFun_ite]
  have h1 : (trialityTwistT6 hyperBilin hyperBilin 1).toFun (u, v) = 1 := by
    rw [trialityTwistT6, trialityTwistT6Pair, one_pow, one_smul, sum_toFun_alg]
    simp_rw [sum_toFun_alg]
    change (∑ p, ∑ q, (twistSurfaceOp B .S p * twistSurfaceOp B .C q).toFun (u, v)) = 1
    simp_rw [hev1]; rw [Finset.sum_eq_single u (fun p _ hp ↦ Finset.sum_eq_zero fun q _ ↦ by
      simp [hp]) (fun h ↦ absurd (Finset.mem_univ _) h), Finset.sum_eq_single v (fun q _ hq ↦ by
      simp [hq]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
  have h2 : (trialityTwistT6Bar hyperBilin hyperBilin 1).toFun (u, v) = -1 := by
    rw [trialityTwistT6Bar, trialityTwistT6Pair, one_pow, one_smul, sum_toFun_alg]
    simp_rw [sum_toFun_alg]
    change (∑ p, ∑ q, (twistSurfaceOp B .C p * twistSurfaceOp B .S q).toFun (u, v)) = -1
    simp_rw [hev2]; rw [Finset.sum_eq_single v (fun p _ hp ↦ Finset.sum_eq_zero fun q _ ↦ by
      simp [hp]) (fun h ↦ absurd (Finset.mem_univ _) h), Finset.sum_eq_single u (fun q _ hq ↦ by
      simp [hq]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp [B, u, v]
  intro heq; rw [congrArg (fun f ↦ f.toFun (u, v)) heq, h2] at h1; norm_num at h1
end SplitSixManifold
end TwistDefectAlgebra

/-! ## 3. Bulk $S_3$ Gauging, Boundary Matching, and Anomaly Obstruction (Sec. 4.2.4) -/

section BulkS3Gauging
section TwistPermAut
variable {V : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V]
  {B : LinearMap.BilinForm (ZMod 2) V}
private lemma eq_sum_smul_twistBasis (f : SymTFTTwistAlgebra B) :
    f = ∑ p : V × V, f.toFun p • twistBasis B p := by
  classical
  ext q; rw [sum_toFun_alg]
  simp only [symTFTTwistAlgebra_smul_toFun, twistBasis_toFun_ite, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single q] <;> simp +contextual
private lemma twistSurfaceOp_pair_mul {B : LinearMap.BilinForm (ZMod 2) V} (hAlt : B.IsAlt)
    {X Y : TrialityLabel} (hXY : X ≠ Y) (p₁ p₂ : V × V) :
    (twistSurfaceOp B X p₁.1 * twistSurfaceOp B Y p₁.2) *
        (twistSurfaceOp B X p₂.1 * twistSurfaceOp B Y p₂.2) =
      modTwoSign (twistCocycle B p₁ p₂) •
        (twistSurfaceOp B X (p₁.1 + p₂.1) * twistSurfaceOp B Y (p₁.2 + p₂.2)) := by
  rw [mul_assoc, ← mul_assoc (twistSurfaceOp B Y p₁.2),
    twistSurfaceOp_comm_of_ne hAlt hXY.symm p₁.2 p₂.1, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm]; simp only [mul_assoc]
  rw [← mul_assoc (twistSurfaceOp B X p₁.1), twistSurfaceOp_mul_self_label,
    twistSurfaceOp_mul_self_label, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    smul_smul, ← modTwoSign_add, ← modTwoSign_add, twistCocycle_apply]; ring_nf
section BasisHom
variable {V₁ V₂ : Type*} [AddCommGroup V₁] [Module (ZMod 2) V₁] [Fintype V₁]
  [AddCommGroup V₂] [Module (ZMod 2) V₂] [Fintype V₂]
  {B₁ : LinearMap.BilinForm (ZMod 2) V₁} {B₂ : LinearMap.BilinForm (ZMod 2) V₂}
private def twistLinOfBasis (φ : V₁ × V₁ → SymTFTTwistAlgebra B₂) :
    SymTFTTwistAlgebra B₁ →ₗ[ℂ] SymTFTTwistAlgebra B₂ where
  toFun f := ∑ p : V₁ × V₁, f.toFun p • φ p
  map_add' f g := by simp_rw [symTFTTwistAlgebra_add_toFun, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [RingHom.id_apply, symTFTTwistAlgebra_smul_toFun]
    simp_rw [← smul_smul, ← Finset.smul_sum]
private lemma twistLinOfBasis_twistBasis (φ : V₁ × V₁ → SymTFTTwistAlgebra B₂) (q : V₁ × V₁) :
    twistLinOfBasis (B₁ := B₁) φ (twistBasis B₁ q) = φ q := by
  classical
  dsimp [twistLinOfBasis]
  rw [Finset.sum_eq_single q (fun p _ hp ↦ by simp [hp.symm])
    (fun h ↦ absurd (Finset.mem_univ _) h)]; simp
private def twistAlgHomOfBasis (φ : V₁ × V₁ → SymTFTTwistAlgebra B₂) (h0 : φ (0, 0) = 1)
    (hmul : ∀ p q, φ p * φ q = modTwoSign (twistCocycle B₁ p q) • φ (p + q)) :
    SymTFTTwistAlgebra B₁ →ₐ[ℂ] SymTFTTwistAlgebra B₂ where
  toFun := twistLinOfBasis φ
  map_zero' := (twistLinOfBasis φ).map_zero
  map_add' := (twistLinOfBasis φ).map_add
  map_one' := by
    change twistLinOfBasis φ 1 = 1; rw [← twistBasis_zero B₁, twistLinOfBasis_twistBasis, h0]
  map_mul' f g := by
    change twistLinOfBasis φ (f * g) = twistLinOfBasis φ f * twistLinOfBasis φ g
    rw [eq_sum_smul_twistBasis f, eq_sum_smul_twistBasis g]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, map_smul, Algebra.smul_mul_assoc,
      Algebra.mul_smul_comm, smul_smul, twistBasis_mul, twistLinOfBasis_twistBasis, hmul]
  commutes' c := by
    change twistLinOfBasis φ (algebraMap ℂ _ c) = algebraMap ℂ _ c
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      (twistLinOfBasis φ).map_smul, ← twistBasis_zero B₁, twistLinOfBasis_twistBasis, h0]
private lemma twistAlgHomOfBasis_twistBasis (φ : V₁ × V₁ → SymTFTTwistAlgebra B₂)
    (h0 : φ (0, 0) = 1)
    (hmul : ∀ p q, φ p * φ q = modTwoSign (twistCocycle B₁ p q) • φ (p + q)) (q : V₁ × V₁) :
    twistAlgHomOfBasis (B₁ := B₁) φ h0 hmul (twistBasis B₁ q) = φ q :=
  twistLinOfBasis_twistBasis φ q
end BasisHom
private def twistPermAlgHom (hAlt : B.IsAlt) (π : Equiv.Perm TrialityLabel) :
    SymTFTTwistAlgebra B →ₐ[ℂ] SymTFTTwistAlgebra B :=
  twistAlgHomOfBasis (fun p ↦ twistSurfaceOp B (π .S) p.1 * twistSurfaceOp B (π .C) p.2)
    (by simp) (twistSurfaceOp_pair_mul hAlt (π.injective.ne (by decide : TrialityLabel.S ≠ .C)))
private lemma twistPermAlgHom_twistSurfaceOp (hAlt : B.IsAlt) (π : Equiv.Perm TrialityLabel)
    (I : TrialityLabel) (x : V) :
    twistPermAlgHom hAlt π (twistSurfaceOp B I x) = twistSurfaceOp B (π I) x := by
  cases I <;> dsimp only [twistPermAlgHom]
  · change twistAlgHomOfBasis _ _ _ (twistBasis B (x, 0)) = _
    rw [twistAlgHomOfBasis_twistBasis]; simp
  · change twistAlgHomOfBasis _ _ _ (twistBasis B (0, x)) = _
    rw [twistAlgHomOfBasis_twistBasis]; simp
  · change twistAlgHomOfBasis _ _ _ (twistBasis B (x, x)) = _
    rw [twistAlgHomOfBasis_twistBasis]; exact twistSurfaceOp_mul_of_ne hAlt
      (π.injective.ne (by decide : TrialityLabel.S ≠ .C))
      (π.injective.ne (by decide : TrialityLabel.S ≠ .V))
      (π.injective.ne (by decide : TrialityLabel.C ≠ .V)) x
private lemma twistPermAlgHom_comp_inv (hAlt : B.IsAlt) (π₁ π₂ : Equiv.Perm TrialityLabel)
    (hinv : ∀ I, π₁ (π₂ I) = I) :
    (twistPermAlgHom (B := B) hAlt π₁).comp (twistPermAlgHom hAlt π₂) = AlgHom.id ℂ _ := by
  apply AlgHom.ext; intro f; conv_lhs => rw [eq_sum_smul_twistBasis f]
  have hSC : ∀ p : V × V, twistBasis B p = twistSurfaceOp B .S p.1 * twistSurfaceOp B .C p.2 :=
    fun p ↦ by simp [twistSurfaceOp, twistBasis_mul]
  simp_rw [AlgHom.comp_apply, hSC, map_sum, map_smul, map_mul, twistPermAlgHom_twistSurfaceOp,
    hinv, ← hSC]; exact (eq_sum_smul_twistBasis f).symm

/-- $S_3$ triality automorphism of `SymTFTTwistAlgebra B` permuting $D_3^{(I)} \mapsto
D_3^{(\pi I)}$ for $\pi \in \mathrm{Perm}(\{S, C, V\})$. -/
def twistPermAut (hAlt : B.IsAlt) (π : Equiv.Perm TrialityLabel) :
    SymTFTTwistAlgebra B ≃ₐ[ℂ] SymTFTTwistAlgebra B :=
  AlgEquiv.ofAlgHom (twistPermAlgHom hAlt π) (twistPermAlgHom hAlt π⁻¹)
    (twistPermAlgHom_comp_inv hAlt π π⁻¹ (by simp))
    (twistPermAlgHom_comp_inv hAlt π⁻¹ π (by simp))

/-- `twistPermAut` acts on surface operators by permuting the triality label. -/
@[simp] theorem twistPermAut_twistSurfaceOp (hAlt : B.IsAlt) (π : Equiv.Perm TrialityLabel)
    (I : TrialityLabel) (x : V) :
    twistPermAut hAlt π (twistSurfaceOp B I x) = twistSurfaceOp B (π I) x :=
  twistPermAlgHom_twistSurfaceOp hAlt π I x

private lemma sum_triality_perm {M : Type*} [AddCommMonoid M]
    (π : Equiv.Perm TrialityLabel) (f : TrialityLabel → M) :
    f (π .S) + f (π .V) + f (π .C) = f .S + f .V + f .C := by
  have hs (g : TrialityLabel → M) : g .S + g .V + g .C = ∑ I, g I := by
    rw [show (Finset.univ : Finset TrialityLabel) = {.S, .V, .C} by decide]; simp [add_assoc]
  exact (hs (f ∘ π)).trans ((Fintype.sum_equiv π _ _ fun _ ↦ rfl).trans (hs f).symm)

/-- $S_3$-invariance of $D_3^{(S)}(x) + D_3^{(V)}(x) + D_3^{(C)}(x)$ (eq. (4.60)). -/
theorem sumD3_s3_invariant (hAlt : B.IsAlt) (π : Equiv.Perm TrialityLabel) (x : V) :
    twistPermAut hAlt π (twistSurfaceOp B .S x + twistSurfaceOp B .V x +
        twistSurfaceOp B .C x) =
      twistSurfaceOp B .S x + twistSurfaceOp B .V x + twistSurfaceOp B .C x := by
  simp_rw [map_add, twistPermAut_twistSurfaceOp]
  exact sum_triality_perm π fun I ↦ twistSurfaceOp B I x
end TwistPermAut
section GaugedTwistInvariance
variable {V₀ V₁ : Type*} [AddCommGroup V₀] [Module (ZMod 2) V₀] [Fintype V₀]
  [AddCommGroup V₁] [Module (ZMod 2) V₁] [Fintype V₁]
  {B₀ : LinearMap.BilinForm (ZMod 2) V₀} {B₁ : LinearMap.BilinForm (ZMod 2) V₁}
@[simp] theorem twistPermAut_dualityTwistD6 (hAlt : (prodBilin B₀ B₁).IsAlt)
    (π : Equiv.Perm TrialityLabel) (N : ℂ) (I : TrialityLabel) :
    twistPermAut hAlt π (dualityTwistD6 B₀ B₁ N I) = dualityTwistD6 B₀ B₁ N (π I) := by
  dsimp [dualityTwistD6]; simp
@[simp] theorem twistPermAut_condensationDefect5 (hAlt : (prodBilin B₀ B₁).IsAlt)
    (π : Equiv.Perm TrialityLabel) (N₀ : ℂ) (I : TrialityLabel) :
    twistPermAut hAlt π (condensationDefect5 B₀ B₁ N₀ I) =
        condensationDefect5 B₀ B₁ N₀ (π I) := by
  dsimp [condensationDefect5, dualityTwistD6Collar]; simp
@[simp] theorem twistPermAut_trialityTwistT6Pair (hAlt : (prodBilin B₀ B₁).IsAlt)
    (π : Equiv.Perm TrialityLabel) (N : ℂ) (I J : TrialityLabel) :
    twistPermAut hAlt π (trialityTwistT6Pair B₀ B₁ N I J) =
      trialityTwistT6Pair B₀ B₁ N (π I) (π J) := by dsimp [trialityTwistT6Pair]; simp
@[simp] theorem twistPermAut_trialityTwistT6PairCollar (hAlt : (prodBilin B₀ B₁).IsAlt)
    (π : Equiv.Perm TrialityLabel) (N₀ : ℂ) (I J : TrialityLabel) :
    twistPermAut hAlt π (trialityTwistT6PairCollar B₀ B₁ N₀ I J) =
      trialityTwistT6PairCollar B₀ B₁ N₀ (π I) (π J) := by dsimp [trialityTwistT6PairCollar]; simp

/-- $S_3$-invariance of $D_6^{(S)} + D_6^{(V)} + D_6^{(C)}$ and its boundary restriction
$D_5^{(S)} + D_5^{(V)} + D_5^{(C)}$ (eqs. (4.61)–(4.62)). -/
theorem sumD6_s3_invariant (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt)
    (π : Equiv.Perm TrialityLabel) (N N₀ : ℂ) :
    twistPermAut (prodBilin_isAlt B₀ B₁ h₀ h₁) π
        (dualityTwistD6 B₀ B₁ N .S + dualityTwistD6 B₀ B₁ N .V + dualityTwistD6 B₀ B₁ N .C) =
      dualityTwistD6 B₀ B₁ N .S + dualityTwistD6 B₀ B₁ N .V + dualityTwistD6 B₀ B₁ N .C ∧
    twistPermAut (prodBilin_isAlt B₀ B₁ h₀ h₁) π
        (condensationDefect5 B₀ B₁ N₀ .S + condensationDefect5 B₀ B₁ N₀ .V +
          condensationDefect5 B₀ B₁ N₀ .C) =
      condensationDefect5 B₀ B₁ N₀ .S + condensationDefect5 B₀ B₁ N₀ .V +
        condensationDefect5 B₀ B₁ N₀ .C :=
  ⟨by simp_rw [map_add, twistPermAut_dualityTwistD6]; exact sum_triality_perm π _,
   by simp_rw [map_add, twistPermAut_condensationDefect5]; exact sum_triality_perm π _⟩

private lemma sum_pair_perm_triality {M : Type*} [AddCommMonoid M]
    (P : TrialityLabel → TrialityLabel → M)
    (hcyc : ∀ {I J K : TrialityLabel}, I ≠ J → I ≠ K → J ≠ K → P I J = P J K)
    (π : Equiv.Perm TrialityLabel) :
    P (π .S) (π .C) + P (π .C) (π .S) = P .S .C + P .C .S := by
  have e2 : P .V .S = P .S .C := hcyc (by decide) (by decide) (by decide)
  have e1 : P .S .V = P .C .S := (hcyc (K := .C) (by decide) (by decide) (by decide)).trans
    (hcyc (K := .S) (by decide) (by decide) (by decide))
  have e3 : P .C .V = P .S .C := (hcyc (K := .S) (by decide) (by decide) (by decide)).trans e2
  have e4 : P .V .C = P .C .S := hcyc (by decide) (by decide) (by decide)
  cases hS : π .S <;> cases hC : π .C <;> (try simp only [e1, e2, e3, e4]) <;>
    first | exact absurd (hS.trans hC.symm) (π.injective.ne (by decide)) |
      exact add_comm (P .C .S) (P .S .C)

/-- $S_3$-invariance of $T_6 + \overline{T}_6$ and its boundary restriction $T_5 + \overline{T}_5$
(eqs. (4.61)–(4.62)). -/
theorem sumT6_s3_invariant (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt)
    (π : Equiv.Perm TrialityLabel) (N N₀ : ℂ) :
    twistPermAut (prodBilin_isAlt B₀ B₁ h₀ h₁) π
        (trialityTwistT6 B₀ B₁ N + trialityTwistT6Bar B₀ B₁ N) =
      trialityTwistT6 B₀ B₁ N + trialityTwistT6Bar B₀ B₁ N ∧
    twistPermAut (prodBilin_isAlt B₀ B₁ h₀ h₁) π
        (trialityTwistT6Collar B₀ B₁ N₀ + trialityTwistT6BarCollar B₀ B₁ N₀) =
      trialityTwistT6Collar B₀ B₁ N₀ + trialityTwistT6BarCollar B₀ B₁ N₀ :=
  ⟨by simp_rw [trialityTwistT6, trialityTwistT6Bar, map_add, twistPermAut_trialityTwistT6Pair]
      exact sum_pair_perm_triality _ (fun {I J K} ↦ trialityTwistT6Pair_cyclic h₀ h₁ N) π,
   by simp_rw [trialityTwistT6Collar, trialityTwistT6BarCollar, map_add,
        twistPermAut_trialityTwistT6PairCollar]
      exact sum_pair_perm_triality _ (fun {I J K} ↦ trialityTwistT6PairCollar_cyclic h₀ h₁ N₀) π⟩
end GaugedTwistInvariance
section BoundaryOrbitAndDirichlet

/-- Orbit-stabilizer data of the $S_3$ boundary action on `PolarizationPair` (eq. (4.65)). -/
theorem s3_polarization_orbit_stabilizer_card (p : PolarizationPair) :
    Nat.card (MulAction.stabilizer (Equiv.Perm TrialityLabel) p) = 1 ∧
      MulAction.orbit (Equiv.Perm TrialityLabel) p = ⊤ ∧
      Nat.card (MulAction.orbit (Equiv.Perm TrialityLabel) p) = 6 :=
  ⟨natCard_stabilizer_polarizationPair p, orbit_polarizationPair_eq_top p,
    natCard_orbit_polarizationPair p⟩

/-- Exact boundary orbit average (eq. (4.65)): $|\mathrm{Stab}(\mathcal{B}^{\mathrm{sym}})|^{-1}
\sum_{g \in S_3} |\mathcal{B}_g^{\mathrm{sym}}\rangle$ equals the sum over all six polarizations
$|L_V, \overline{L}_C\rangle + \cdots + |L_S, \overline{L}_C\rangle$. -/
theorem s3_boundary_orbit_sum {M : Type*} [AddCommMonoid M] [Module ℚ M]
    (f : PolarizationPair → M) (p : PolarizationPair) :
    (Nat.card (MulAction.stabilizer (Equiv.Perm TrialityLabel) p) : ℚ)⁻¹ •
        ∑ g : Equiv.Perm TrialityLabel, f (g • p) =
      f so8Minus + f sc8Plus + f ss8Minus + f so8Plus + f sc8Minus + f ss8Plus := by
  rw [natCard_stabilizer_polarizationPair p, Nat.cast_one, inv_one, one_smul]
  have hbij : Function.Bijective (fun g : Equiv.Perm TrialityLabel ↦ g • p) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun g₁ g₂ hg ↦ by
      have hm : g₂⁻¹ * g₁ ∈ (⊥ : Subgroup _) := stabilizer_polarizationPair_eq_bot p ▸
        MulAction.mem_stabilizer_iff.mpr (by dsimp only at hg; rw [mul_smul, hg, inv_smul_smul])
      exact (inv_mul_eq_one.mp (Subgroup.mem_bot.mp hm)).symm, by
      rw [Fintype.card_perm, show Fintype.card TrialityLabel = 3 from rfl,
        card_polarizationPair]; decide⟩
  rw [Fintype.sum_equiv (Equiv.ofBijective _ hbij) (fun g ↦ f (g • p)) f fun _ ↦ rfl,
    Fintype.sum_equiv polarizationPairEquivFinSix f
      (fun i ↦ f (polarizationPairEquivFinSix.symm i)) (fun _ ↦ by simp), Fin.sum_univ_six]
  change f ss8Plus + f sc8Plus + f so8Plus + f ss8Minus + f sc8Minus + f so8Minus = _
  simp only [add_assoc]; ac_rfl

private lemma thirdLabel_apply (a b : TrialityLabel) :
    thirdLabel a b = match a, b with
      | .S, .C | .C, .S => .V | .S, .V | .V, .S => .C | .C, .V | .V, .C => .S
      | .S, .S => .C | .C, .C => .V | .V, .V => .S := by cases a <;> cases b <;> rfl

/-- Collar linear projection killing the Dirichlet label `I` and fixing the Neumann label `J`. -/
@[expose] def collarDirichletProj {V₀ : Type*} [AddCommGroup V₀]
    (I J : TrialityLabel) : V₀ × V₀ → V₀ × V₀ := match I, J with
  | .S, .C => fun q ↦ (0, q.2) | .S, .V => fun q ↦ (q.2, q.2)
  | .C, .S => fun q ↦ (q.1, 0) | .C, .V => fun q ↦ (q.1, q.1)
  | .V, .S => fun q ↦ (q.1 + q.2, 0) | .V, .C => fun q ↦ (0, q.1 + q.2)
  | _, _ => id

private lemma collarDirichletProj_zero {V₀ : Type*} [AddCommGroup V₀] (I J : TrialityLabel) :
    collarDirichletProj I J (0 : V₀ × V₀) = 0 := by
  cases I <;> cases J <;> simp [collarDirichletProj]
private lemma thirdLabel_ne_right {J I : TrialityLabel} (h : J ≠ I) : thirdLabel J I ≠ I := by
  cases J <;> cases I <;> solve | exact absurd rfl h | decide
private lemma collarDirichletProj_eval {V₀ : Type*} [AddCommGroup V₀] [Module (ZMod 2) V₀]
    (p : PolarizationPair) (x : V₀) :
    collarDirichletProj p.magnetic p.electric (twistCoord p.magnetic x) = 0 ∧
    collarDirichletProj p.magnetic p.electric (twistCoord p.electric x) =
      twistCoord p.electric x ∧
    collarDirichletProj p.magnetic p.electric (twistCoord (thirdLabel p.electric p.magnetic) x) =
      twistCoord p.electric x := by
  obtain ⟨J, I, hne⟩ := p; cases J <;> cases I <;> first | exact absurd rfl hne |
    (refine ⟨?_, ?_, ?_⟩ <;>
      simp [collarDirichletProj, thirdLabel_apply, module_zmod2_add_self])
private def boundaryDirichletMap {V₀ V₁ : Type*} [AddCommGroup V₀]
    (p : PolarizationPair) (q : (V₀ × V₁) × (V₀ × V₁)) : (V₀ × V₁) × (V₀ × V₁) :=
  let c := collarDirichletProj p.magnetic p.electric (q.1.1, q.2.1)
  ((c.1, q.1.2), (c.2, q.2.2))
private lemma boundaryDirichletMap_add {V₀ V₁ : Type*} [AddCommGroup V₀] [AddCommGroup V₁]
    (p : PolarizationPair) (q₁ q₂ : (V₀ × V₁) × (V₀ × V₁)) :
    boundaryDirichletMap p (q₁ + q₂) = boundaryDirichletMap p q₁ + boundaryDirichletMap p q₂ := by
  obtain ⟨J, I, _⟩ := p
  cases J <;> cases I <;> ext <;> simp [boundaryDirichletMap, collarDirichletProj] <;> abel
private lemma boundaryDirichletMap_zero {V₀ V₁ : Type*} [AddCommGroup V₀] [AddCommGroup V₁]
    (p : PolarizationPair) : boundaryDirichletMap p (0 : (V₀ × V₁) × (V₀ × V₁)) = 0 := by
  simp only [boundaryDirichletMap, Prod.fst_zero, Prod.snd_zero,
    show ((0 : V₀), (0 : V₀)) = 0 from rfl, collarDirichletProj_zero]; rfl
section DirichletAndStacking
variable {V₀ V₁ : Type*} [AddCommGroup V₀] [Module (ZMod 2) V₀] [Fintype V₀]
  [AddCommGroup V₁] [Module (ZMod 2) V₁] [Fintype V₁]

/-- Dirichlet/Neumann restriction $\mathbb{C}$-algebra endomorphism on the collar-trivialized
algebra `SymTFTTwistAlgebra (prodBilin 0 B₁)` for a boundary polarization $p = (L_J,
\overline{L}_I)$ (Sec. 4.2.4 lines 1771–1785). -/
def dirichletBoundaryHom (B₁ : LinearMap.BilinForm (ZMod 2) V₁) (p : PolarizationPair) :
    SymTFTTwistAlgebra (prodBilin (V₀ := V₀) 0 B₁) →ₐ[ℂ]
      SymTFTTwistAlgebra (prodBilin (V₀ := V₀) 0 B₁) :=
  twistAlgHomOfBasis (fun q ↦ twistBasis (prodBilin (V₀ := V₀) 0 B₁) (boundaryDirichletMap p q))
    (by rw [show ((0 : V₀ × V₁), (0 : V₀ × V₁)) = 0 from rfl, boundaryDirichletMap_zero,
      show (0 : (V₀ × V₁) × (V₀ × V₁)) = (0, 0) from rfl, twistBasis_zero])
    (fun q₁ q₂ ↦ by
      rw [twistBasis_mul, ← boundaryDirichletMap_add,
        show twistCocycle (prodBilin (V₀ := V₀) 0 B₁) (boundaryDirichletMap p q₁)
          (boundaryDirichletMap p q₂) = twistCocycle (prodBilin (V₀ := V₀) 0 B₁) q₁ q₂ by
          simp [boundaryDirichletMap, twistCocycle_apply, prodBilin_apply]])
private lemma dirichletBoundaryHom_twistBasis (B₁ : LinearMap.BilinForm (ZMod 2) V₁)
    (p : PolarizationPair) (q : (V₀ × V₁) × (V₀ × V₁)) :
    dirichletBoundaryHom B₁ p (twistBasis (prodBilin (V₀ := V₀) 0 B₁) q) =
      twistBasis (prodBilin (V₀ := V₀) 0 B₁) (boundaryDirichletMap p q) :=
  twistAlgHomOfBasis_twistBasis _ _ _ q
private lemma dirichletBoundaryHom_collar_surface (B₁ : LinearMap.BilinForm (ZMod 2) V₁)
    (p : PolarizationPair) (L : TrialityLabel) (x₀ : V₀) :
    dirichletBoundaryHom B₁ p (twistSurfaceOp (prodBilin (V₀ := V₀) 0 B₁) L (x₀, 0)) =
      twistBasis (prodBilin (V₀ := V₀) 0 B₁)
        (let c := collarDirichletProj p.magnetic p.electric (twistCoord L x₀)
         ((c.1, (0 : V₁)), (c.2, (0 : V₁)))) := by
  change dirichletBoundaryHom B₁ p (twistBasis _ (twistCoord L (x₀, (0 : V₁)))) = _
  rw [dirichletBoundaryHom_twistBasis]; cases L <;> rfl

/-- Boundary restriction of collar surface operators (lines 1771–1785): Dirichlet kills $I$,
Neumann preserves $J$, and $K$ projects to $J$, while bulk/tail operators on $V_1$ are fixed. -/
theorem dirichletBoundaryHom_surface_eval (B₁ : LinearMap.BilinForm (ZMod 2) V₁)
    (p : PolarizationPair) (L : TrialityLabel) (x₀ : V₀) (x₁ : V₁) :
    dirichletBoundaryHom B₁ p
        (twistSurfaceOp (prodBilin (V₀ := V₀) 0 B₁) p.magnetic (x₀, 0)) = 1 ∧
    dirichletBoundaryHom B₁ p (twistSurfaceOp (prodBilin (V₀ := V₀) 0 B₁) p.electric (x₀, 0)) =
      twistSurfaceOp (prodBilin (V₀ := V₀) 0 B₁) p.electric (x₀, 0) ∧
    dirichletBoundaryHom B₁ p
        (twistSurfaceOp (prodBilin (V₀ := V₀) 0 B₁) (thirdLabel p.electric p.magnetic) (x₀, 0)) =
      twistSurfaceOp (prodBilin (V₀ := V₀) 0 B₁) p.electric (x₀, 0) ∧
    dirichletBoundaryHom B₁ p (twistSurfaceOp (prodBilin (V₀ := V₀) 0 B₁) L (0, x₁)) =
      twistSurfaceOp (prodBilin (V₀ := V₀) 0 B₁) L (0, x₁) := by
  obtain ⟨hm, he, hk⟩ := collarDirichletProj_eval p x₀
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dirichletBoundaryHom_collar_surface, hm]; exact twistBasis_zero _
  · rw [dirichletBoundaryHom_collar_surface, he]; cases p.electric <;> rfl
  · rw [dirichletBoundaryHom_collar_surface, hk]; cases p.electric <;> rfl
  · change dirichletBoundaryHom B₁ p (twistBasis _ (twistCoord L ((0 : V₀), x₁))) = _
    rw [dirichletBoundaryHom_twistBasis]
    have hz := collarDirichletProj_zero (V₀ := V₀) p.magnetic p.electric
    cases L <;> simp only [boundaryDirichletMap, twistSurfaceOp, twistCoord,
      Prod.fst_zero, Prod.snd_zero, show ((0 : V₀), (0 : V₀)) = 0 from rfl, hz] <;> rfl

/-- Boundary evaluation of duality twist collars (eq. (4.66)): $D_5^{(I)}$ trivializes while
$D_5^{(K)}|_{(L_J, \overline{L}_I)} = \mathcal{C}_5^{\mathbb{Z}_2^{(J)}}$. -/
theorem dirichletBoundaryHom_dualityTwistD6Collar (B₁ : LinearMap.BilinForm (ZMod 2) V₁)
    (p : PolarizationPair) (N₀ : ℂ) :
    dirichletBoundaryHom B₁ p (dualityTwistD6Collar (V₀ := V₀) 0 B₁ N₀ p.magnetic) =
      (N₀ * (Fintype.card V₀ : ℂ)) • 1 ∧
    dirichletBoundaryHom B₁ p
        (dualityTwistD6Collar (V₀ := V₀) 0 B₁ N₀ (thirdLabel p.electric p.magnetic)) =
      condensationDefect5 (V₀ := V₀) 0 B₁ N₀ p.electric := by
  dsimp [dualityTwistD6Collar, condensationDefect5]; refine ⟨?_, ?_⟩
  · simp only [map_smul, map_sum, (dirichletBoundaryHom_surface_eval B₁ p .S _ 0).1,
      Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  · simp only [map_smul, map_sum, (dirichletBoundaryHom_surface_eval B₁ p .S _ 0).2.2.1]

/-- Boundary condensation defect identifications (eq. (4.69)):
$\mathcal{C}_5^{\mathbb{Z}_2^{(I)} \times \mathbb{Z}_2^{(J)}} =
\mathcal{C}_5^{\mathbb{Z}_2^{(J)} \times \mathbb{Z}_2^{(K)}}$ in bulk and
$\mathcal{C}_5^{\mathbb{Z}_2^{(J)} \times \mathbb{Z}_2^{(I)}}|_{p} =
\mathcal{C}_5^{\mathbb{Z}_2^{(K)}}|_{p}$ when $N_0 |V_0| = 1$. -/
theorem condensation_5_identifications_4_69 {B₀ : LinearMap.BilinForm (ZMod 2) V₀}
    (B₁ : LinearMap.BilinForm (ZMod 2) V₁) (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt)
    (p : PolarizationPair) (N₀ : ℂ) :
    (condensationDefect5Pair B₀ B₁ N₀ p.magnetic p.electric =
      condensationDefect5Pair B₀ B₁ N₀ p.electric (thirdLabel p.electric p.magnetic)) ∧
    (dirichletBoundaryHom B₁ p
        (condensationDefect5Pair (V₀ := V₀) 0 B₁ N₀ p.electric p.magnetic) =
      (N₀ * (Fintype.card V₀ : ℂ)) • dirichletBoundaryHom B₁ p
        (condensationDefect5 (V₀ := V₀) 0 B₁ N₀ (thirdLabel p.electric p.magnetic))) := by
  refine ⟨trialityTwistT6PairCollar_cyclic h₀ h₁ N₀ p.ne.symm
    (thirdLabel_ne_right p.ne).symm (thirdLabel_ne_left p.ne).symm, ?_⟩
  rw [(dirichletBoundaryHom_dualityTwistD6Collar B₁ p N₀).2]
  simp only [condensationDefect5Pair, trialityTwistT6PairCollar, condensationDefect5,
    dualityTwistD6Collar, map_smul, map_sum, map_mul,
    (dirichletBoundaryHom_surface_eval B₁ p .S _ 0).1,
    (dirichletBoundaryHom_surface_eval B₁ p .S _ 0).2.1, mul_one, Finset.sum_const,
    Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  rw [← Finset.smul_sum, smul_smul]; congr 1; ring

variable (B₀ : LinearMap.BilinForm (ZMod 2) V₀) (B₁ : LinearMap.BilinForm (ZMod 2) V₁)

/-- Stacked boundary duality defect $\mathcal{D}_5^{\mathcal{B}^{\mathrm{sym}}} =
\mathcal{Z}_{Y, M_6^{\ge 0}} \, D_6^{(K)}$ (eq. (4.67)). -/
@[expose] def stackedDualityTwist (N N₁ : ℂ) (q₁ : QuadraticForm (ZMod 2) V₁)
    (p : PolarizationPair) : SymTFTTwistAlgebra (prodBilin B₀ B₁) :=
  arfKervairePartition N₁ q₁ • dualityTwistD6 B₀ B₁ N (thirdLabel p.electric p.magnetic)

/-- Shifted tail factor of `stackedDualityTwist`. -/
@[expose] def stackedDualityTwistTail (N₁ : ℂ) (q₁ : QuadraticForm (ZMod 2) V₁)
    (p : PolarizationPair) : SymTFTTwistAlgebra (prodBilin B₀ B₁) :=
  arfKervairePartition N₁ q₁ • dualityTwistD6Tail B₀ B₁ N₁ (thirdLabel p.electric p.magnetic)

/-- Stacked boundary triality defect $\mathcal{T}_5^{\mathcal{B}^{\mathrm{sym}}} =
\mathcal{Z}_{Y, M_6^{\ge 0}} \, T_6^{(I, J)}$ (eq. (4.68)). -/
@[expose] def stackedTrialityTwist (N N₁ : ℂ) (q₁ : QuadraticForm (ZMod 2) V₁)
    (I J : TrialityLabel) : SymTFTTwistAlgebra (prodBilin B₀ B₁) :=
  arfKervairePartition N₁ q₁ • trialityTwistT6Pair B₀ B₁ N I J

/-- Shifted tail factor of `stackedTrialityTwist`. -/
@[expose] def stackedTrialityTwistTail (N₁ : ℂ) (q₁ : QuadraticForm (ZMod 2) V₁)
    (I J : TrialityLabel) : SymTFTTwistAlgebra (prodBilin B₀ B₁) :=
  arfKervairePartition N₁ q₁ • trialityTwistT6PairTail B₀ B₁ N₁ I J

/-- Stacked conjugate boundary triality defect
$\overline{\mathcal{T}}_5^{\mathcal{B}^{\mathrm{sym}}} =
\mathcal{Z}_{Y, M_6^{\ge 0}} \, \overline{T}_6^{(J, I)}$ (eq. (4.68)). -/
@[expose] def stackedTrialityBarTwist (N N₁ : ℂ) (q₁ : QuadraticForm (ZMod 2) V₁)
    (I J : TrialityLabel) : SymTFTTwistAlgebra (prodBilin B₀ B₁) :=
  arfKervairePartition N₁ q₁ • trialityTwistT6Pair B₀ B₁ N J I

/-- Shifted tail factor of `stackedTrialityBarTwist`. -/
@[expose] def stackedTrialityBarTwistTail (N₁ : ℂ) (q₁ : QuadraticForm (ZMod 2) V₁)
    (I J : TrialityLabel) : SymTFTTwistAlgebra (prodBilin B₀ B₁) :=
  arfKervairePartition N₁ q₁ • trialityTwistT6PairTail B₀ B₁ N₁ J I
private lemma smul_sq_one_mul {A : Type*} [Ring A] [Algebra ℂ A] {c : ℂ} (hc : c * c = 1)
    (a b : A) : (c • a) * (c • b) = a * b := by
  rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, hc, one_smul]

/-- All 8 boundary $S_3$-ality fusion equations (eq. (4.70), lines 1829–1839) for a polarization
$p = (L_J, \overline{L}_I)$ with third label $K \neq J, I$: duality–duality, the four triality
fusions, the two duality–triality fusions producing $D_6^{(J)}$, and boundary commutativity
$\mathcal{D}_5 \otimes \mathcal{T}_5 = \overline{\mathcal{T}}_5 \otimes \mathcal{D}_5$. -/
theorem boundary_fusions_4_70 {B₀ : LinearMap.BilinForm (ZMod 2) V₀}
    {B₁ : LinearMap.BilinForm (ZMod 2) V₁} (h₀ : B₀.IsAlt) (h₁ : B₁.IsAlt)
    (hB₁ : B₁.Nondegenerate) {q₁ : QuadraticForm (ZMod 2) V₁}
    (hq₁ : ∀ x y, QuadraticMap.polar q₁ x y = B₁ x y)
    {N₀ N₁ : ℂ} (hnorm₁ : N₁ ^ 2 * (Fintype.card V₁ : ℂ) = 1) (p : PolarizationPair) :
    let I := p.magnetic; let J := p.electric; let K := thirdLabel J I
    (stackedDualityTwist B₀ B₁ (N₀ * N₁) N₁ q₁ p *
        stackedDualityTwistTail B₀ B₁ N₁ q₁ p = condensationDefect5 B₀ B₁ N₀ K) ∧
    (stackedTrialityBarTwist B₀ B₁ (N₀ * N₁) N₁ q₁ I J *
        stackedTrialityTwistTail B₀ B₁ N₁ q₁ I J = condensationDefect5Pair B₀ B₁ N₀ J I) ∧
    (stackedTrialityTwist B₀ B₁ (N₀ * N₁) N₁ q₁ I J *
        stackedTrialityBarTwistTail B₀ B₁ N₁ q₁ I J = condensationDefect5Pair B₀ B₁ N₀ I J) ∧
    (stackedTrialityTwist B₀ B₁ (N₀ * N₁) N₁ q₁ I J *
        stackedTrialityTwistTail B₀ B₁ N₁ q₁ I J =
      arfKervairePartition N₁ q₁ •
        (condensationDefect5Pair B₀ B₁ N₀ I J * stackedTrialityBarTwistTail B₀ B₁ N₁ q₁ I J)) ∧
    (stackedTrialityBarTwist B₀ B₁ (N₀ * N₁) N₁ q₁ I J *
        stackedTrialityBarTwistTail B₀ B₁ N₁ q₁ I J =
      arfKervairePartition N₁ q₁ •
        (condensationDefect5Pair B₀ B₁ N₀ J I * stackedTrialityTwistTail B₀ B₁ N₁ q₁ I J)) ∧
    (stackedDualityTwist B₀ B₁ (N₀ * N₁) N₁ q₁ p *
        stackedTrialityBarTwistTail B₀ B₁ N₁ q₁ I J =
      condensationDefect5 B₀ B₁ N₀ K * dualityTwistD6Tail B₀ B₁ N₁ J) ∧
    (stackedTrialityTwist B₀ B₁ (N₀ * N₁) N₁ q₁ I J *
        stackedDualityTwistTail B₀ B₁ N₁ q₁ p =
      condensationDefect5Pair B₀ B₁ N₀ K I * dualityTwistD6Tail B₀ B₁ N₁ J) ∧
    (N₀ * (Fintype.card V₀ : ℂ) = 1 →
      dirichletBoundaryHom B₁ p
          (stackedDualityTwist (V₀ := V₀) 0 B₁ (N₀ * N₁) N₁ q₁ p *
            stackedTrialityTwistTail (V₀ := V₀) 0 B₁ N₁ q₁ I J) =
        dirichletBoundaryHom B₁ p
          (stackedTrialityBarTwist (V₀ := V₀) 0 B₁ (N₀ * N₁) N₁ q₁ I J *
            stackedDualityTwistTail (V₀ := V₀) 0 B₁ N₁ q₁ p)) := by
  have hZY : arfKervairePartition N₁ q₁ * arfKervairePartition N₁ q₁ = 1 := by
    rw [← sq, arfKervairePartition_sq hB₁ hq₁ N₁, hnorm₁]
  have hIJK : p.magnetic ≠ p.electric ∧ p.magnetic ≠ thirdLabel p.electric p.magnetic ∧
      p.electric ≠ thirdLabel p.electric p.magnetic :=
    ⟨p.ne.symm, (thirdLabel_ne_right p.ne).symm, (thirdLabel_ne_left p.ne).symm⟩
  dsimp only [stackedDualityTwist, stackedDualityTwistTail, stackedTrialityTwist,
    stackedTrialityTwistTail, stackedTrialityBarTwist, stackedTrialityBarTwistTail]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [smul_sq_one_mul hZY, dualityTwistD6_full_mul_tail h₁ hB₁, hnorm₁, one_smul]
  · rw [smul_sq_one_mul hZY, t6Pair_full_mul_rev_tail h₀ h₁ hB₁ N₀ N₁, hnorm₁, one_pow, one_smul]
  · rw [smul_sq_one_mul hZY, t6Pair_full_mul_rev_tail h₀ h₁ hB₁ N₀ N₁, hnorm₁, one_pow, one_smul]
  · rw [smul_sq_one_mul hZY, t6Pair_full_mul_self_tail h₀ h₁ hB₁ N₀ N₁ hIJK.1 hIJK.2.1 hIJK.2.2,
      hnorm₁, one_smul, Algebra.mul_smul_comm, smul_smul, hZY, one_smul]
  · rw [smul_sq_one_mul hZY,
      t6Pair_full_mul_self_tail h₀ h₁ hB₁ N₀ N₁ hIJK.1.symm hIJK.2.2 hIJK.2.1,
      hnorm₁, one_smul, Algebra.mul_smul_comm, smul_smul, hZY, one_smul]
  · rw [smul_sq_one_mul hZY, trialityTwistT6PairTail_cyclic h₀ h₁ N₁ hIJK.1.symm hIJK.2.2
        hIJK.2.1, trialityTwistT6PairTail_cyclic h₀ h₁ N₁ hIJK.2.1 hIJK.1 hIJK.2.2.symm,
      dualityTwistD6_full_mul_t6Bar_tail h₁ hB₁, hnorm₁, one_smul]
  · rw [smul_sq_one_mul hZY, trialityTwistT6Pair_cyclic h₀ h₁ (N₀ * N₁) hIJK.1 hIJK.2.1 hIJK.2.2,
      trialityTwistT6_full_mul_duality_tail h₀ h₁ hB₁ (N₀ := N₀) (N₁ := N₁) hIJK.2.2 hIJK.1.symm
        hIJK.2.1.symm, hnorm₁, one_smul]
  · intro hN₀
    have h0 : (0 : LinearMap.BilinForm (ZMod 2) V₀).IsAlt := fun _ ↦ rfl
    have hcid := (condensation_5_identifications_4_69 B₁ h0 h₁ p N₀).2
    rw [smul_sq_one_mul hZY, smul_sq_one_mul hZY,
      trialityTwistT6PairTail_cyclic h0 h₁ N₁ hIJK.1 hIJK.2.1 hIJK.2.2,
      dualityTwistD6_full_mul_t6_tail h0 h₁ hB₁ (N₀ := N₀) (N₁ := N₁) hIJK.2.2 hIJK.1.symm
        hIJK.2.1.symm, hnorm₁, one_smul,
      trialityTwistT6Pair_cyclic h0 h₁ (N₀ * N₁) hIJK.1.symm hIJK.2.2 hIJK.2.1,
      trialityTwistT6Pair_cyclic h0 h₁ (N₀ * N₁) hIJK.2.1 hIJK.1 hIJK.2.2.symm,
      trialityTwistT6Bar_full_mul_duality_tail h0 h₁ hB₁ (N₀ := N₀) (N₁ := N₁) hIJK.2.2
        hIJK.1.symm hIJK.2.1.symm, hnorm₁, one_smul, map_mul, map_mul]
    dsimp only [condensationDefect5, condensationDefect5Pair] at hcid ⊢
    rw [trialityTwistT6PairCollar_cyclic h0 h₁ N₀ hIJK.2.2.symm hIJK.2.1.symm hIJK.1.symm,
      hcid, hN₀, one_smul]
end DirichletAndStacking
end BoundaryOrbitAndDirichlet

/-- 't Hooft anomaly bridge (lines 1844–1852): no bilinear Lagrangian subgroup of
`So8DefectGroup` is invariant under `gs3`, $\mathbb{Z}_3$, or $S_3$, whereas $\langle
\mathrm{GS2}^{(I)} \rangle$ fixes `lagrangianSubgroup I` (hence $S_3$-ality is intrinsically
non-invertible). -/
theorem s3_ality_anomaly_obstruction :
    (¬ ∃ H : AddSubgroup So8DefectGroup,
      so8DefectQuadModule.toFiniteBilinearModule.IsLagrangian H ∧
        H.map gs3.discriminantGroupEquiv.toAddEquiv = H) ∧
    (¬ ∃ H : AddSubgroup So8DefectGroup,
      so8DefectQuadModule.toFiniteBilinearModule.IsLagrangian H ∧
        ∀ g ∈ Subgroup.zpowers gs3, H.map g.discriminantGroupEquiv.toAddEquiv = H) ∧
    (¬ ∃ H : AddSubgroup So8DefectGroup,
      so8DefectQuadModule.toFiniteBilinearModule.IsLagrangian H ∧
        ∀ π : Equiv.Perm TrialityLabel,
          H.map (gsIsometry π).discriminantGroupEquiv.toAddEquiv = H) ∧
    (∀ I : TrialityLabel, ∀ g ∈ Subgroup.zpowers (gs2 I),
      (lagrangianSubgroup I).map g.discriminantGroupEquiv.toAddEquiv = lagrangianSubgroup I) :=
  ⟨no_lagrangian_subgroup_fixed_by_gs3, no_lagrangian_subgroup_fixed_by_z3,
    no_lagrangian_subgroup_fixed_by_s3, zpowers_gs2_fixes_lagrangianSubgroup⟩
end BulkS3Gauging

/-! ## 4. Bosonic 7d Dijkgraaf–Witten Presentation and Sharp Interface Repair (App. C) -/

section AppendixCBosonicDW

/-- Skew-symmetric $K$-matrix written in Appendix C (eq. (C.2)):
$K = \begin{pmatrix} 0 & 2 \\ -2 & 0 \end{pmatrix}$. -/
@[expose] def bosonicDWKMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![0, 2; -2, 0]

/-- Symmetric 7d $\mathbb{Z}_2$ Dijkgraaf–Witten $K$-matrix
$K_{\mathbb{Z}_2} = \begin{pmatrix} 0 & 2 \\ 2 & 0 \end{pmatrix}$ compatible with the quadratic
spin formula (4.3) producing spins $(0, 0, 1/2)$ in eq. (C.4). -/
@[expose] def symDWKMatrix : Matrix (Fin 2) (Fin 2) ℤ := !![0, 2; 2, 0]

theorem bosonicDWKMatrix_det : bosonicDWKMatrix.det = 4 := by decide
theorem symDWKMatrix_isSymm : symDWKMatrix.IsSymm := by decide
theorem symDWKMatrix_diag_even : ∀ i : Fin 2, Even (symDWKMatrix i i) := by
  intro i; fin_cases i <;> decide
theorem symDWKMatrix_det : symDWKMatrix.det = -4 := by decide
theorem symDWKMatrix_det_ne_zero : symDWKMatrix.det ≠ 0 := by rw [symDWKMatrix_det]; norm_num
private lemma symDWKMatrix_inv_rat :
    (symDWKMatrix.map (Int.cast : ℤ → ℚ))⁻¹ = !![(0 : ℚ), 1 / 2; 1 / 2, 0] :=
  Matrix.inv_eq_left_inv <| by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [symDWKMatrix, Matrix.mul_apply]

/-- Both `bosonicDWKMatrix` and `symDWKMatrix` cut out the same sublattice $2 \mathbb{Z}^2$,
hence the same defect group $\mathbb{Z}^2 / 2\mathbb{Z}^2 \simeq^+ \mathbb{Z}_2 \times
\mathbb{Z}_2$. -/
theorem defectSubmodule_bosonicDW_eq_symDW :
    defectSubmodule bosonicDWKMatrix = defectSubmodule symDWKMatrix := by
  ext v; constructor <;> rintro ⟨w, rfl⟩ <;> refine ⟨![-w 0, w 1], ?_⟩ <;>
    ext i <;> fin_cases i <;> simp [bosonicDWKMatrix, symDWKMatrix, Matrix.mulVec, dotProduct]

/-- Canonical isomorphism $\mathbb{Z}^2 / K_{\mathbb{Z}_2} \mathbb{Z}^2 \simeq^+ \mathbb{Z}_2
\times \mathbb{Z}_2$ for the 7d Dijkgraaf–Witten defect group (eq. (C.3)). -/
@[expose] noncomputable def dwDefectGroupEquiv :
    MatrixDefectGroup symDWKMatrix ≃+ ZMod 2 × ZMod 2 where
  toFun := Quotient.lift (fun v ↦ ((v 0 : ZMod 2), (v 1 : ZMod 2))) fun u v huv ↦ by
    obtain ⟨w, hw⟩ := (Submodule.quotientRel_def (defectSubmodule symDWKMatrix)).mp huv
    have hc (i : Fin 2) : u i - v i = (symDWKMatrix *ᵥ w) i := by
      simpa [mulVecLin_apply, sub_eq_add_neg] using (congrFun hw i).symm
    ext <;> rw [← sub_eq_zero, ← Int.cast_sub, hc] <;>
      simp [symDWKMatrix, mulVec, dotProduct, show (2 : ZMod 2) = 0 from rfl]
  invFun ab := Submodule.Quotient.mk ![((ab.1.val : ℕ) : ℤ), ((ab.2.val : ℕ) : ℤ)]
  left_inv := Quotient.ind fun v ↦ Eq.symm <|
      (Submodule.Quotient.eq (defectSubmodule symDWKMatrix)).mpr <| by
    have hd (i : Fin 2) : ∃ k : ℤ, v i - (((v i : ZMod 2).val : ℕ) : ℤ) = 2 * k :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp (by simp)
    obtain ⟨k₀, hk₀⟩ := hd 0; obtain ⟨k₁, hk₁⟩ := hd 1
    refine ⟨![k₁, k₀], ?_⟩; ext i; fin_cases i <;>
      simpa [symDWKMatrix, mulVec, dotProduct, mulVecLin_apply] using
        (by first | exact hk₀.symm | exact hk₁.symm)
  right_inv := fun ⟨a, b⟩ ↦ by
    change ((![((a.val : ℕ) : ℤ), ((b.val : ℕ) : ℤ)] 0 : ZMod 2),
      (![((a.val : ℕ) : ℤ), ((b.val : ℕ) : ℤ)] 1 : ZMod 2)) = (a, b); simp
  map_add' x y := by
    induction x using Submodule.Quotient.induction_on with | _ u =>
    induction y using Submodule.Quotient.induction_on with | _ v =>
    rw [← Submodule.Quotient.mk_add]
    change (((u + v) 0 : ZMod 2), ((u + v) 1 : ZMod 2)) =
      ((u 0 : ZMod 2), (u 1 : ZMod 2)) + ((v 0 : ZMod 2), (v 1 : ZMod 2)); simp
@[simp] theorem dwDefectGroupEquiv_mk (v : Fin 2 → ℤ) :
    dwDefectGroupEquiv (Submodule.Quotient.mk v) = ((v 0 : ZMod 2), (v 1 : ZMod 2)) := rfl

/-- Exact spins $(0, 0, 1/2)$ and braiding of the 7d DW theory (eq. (C.4)):
$s((1,0)) = 0$, $s((0,1)) = 0$, $s((1,1)) = 1/2$. -/
theorem dwSpin_and_braiding :
    let s := defectSpin symDWKMatrix_isSymm symDWKMatrix_diag_even symDWKMatrix_det_ne_zero
    let b := defectBraiding symDWKMatrix_isSymm symDWKMatrix_det_ne_zero
    s (Submodule.Quotient.mk ![0, 0]) = 0 ∧ s (Submodule.Quotient.mk ![1, 0]) = 0 ∧
      s (Submodule.Quotient.mk ![0, 1]) = 0 ∧
      s (Submodule.Quotient.mk ![1, 1]) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) ∧
      b (Submodule.Quotient.mk ![1, 0]) (Submodule.Quotient.mk ![0, 1]) =
        ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [defectSpin_mk, defectBraiding_mk, Int.coe_castRingHom, dotProduct, mulVec,
      Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Int.cast_zero, Int.cast_one]
     rw [symDWKMatrix_inv_rat]; norm_num)

/-- Non-equivalence of quadratic defect groups (`lines 2388`): no group isomorphism from
`MatrixDefectGroup symDWKMatrix` to `So8DefectGroup` preserves quadratic spin, since `(0, 0, 1/2)`
cannot match `(1/2, 1/2, 1/2)`. -/
theorem bosonicDW_not_spin_iso_so8 :
    ¬ ∃ e : MatrixDefectGroup symDWKMatrix ≃+ So8DefectGroup,
      ∀ x, so8Spin (e x) =
        defectSpin symDWKMatrix_isSymm symDWKMatrix_diag_even symDWKMatrix_det_ne_zero x := by
  rintro ⟨e, he⟩
  let u : MatrixDefectGroup symDWKMatrix := Submodule.Quotient.mk ![1, 0]
  have hu_ne : u ≠ 0 := fun hu ↦ absurd
    (show (1 : ZMod 2) = 0 from congrArg (fun z ↦ (dwDefectGroupEquiv z).1) hu) (by decide)
  have hso : so8Spin (e u) = ((1 / 2 : ℚ) : AddCircle (1 : ℚ)) := by
    rcases so8DefectGroup_eq_zero_or_defectClass (e u) with h0 | ⟨I, hI⟩
    · exact absurd h0 ((map_ne_zero_iff e.toAddMonoidHom e.injective).mpr hu_ne)
    · rw [hI, so8Spin_defectClass]
  rw [he u, dwSpin_and_braiding.2.1, eq_comm, AddCircle.coe_eq_zero_iff] at hso
  obtain ⟨k, hk⟩ := hso; rw [zsmul_one] at hk
  have : (2 * k : ℤ) = 1 := by exact_mod_cast (by push_cast; linarith : ((2 * k : ℤ) : ℚ) = 1)
  omega

/-- Appendix C topological manipulations $\tau$, $\sigma\tau$, $\tau\sigma$, and $\tau\sigma\tau$
on `p = (L_J, \overline{L}_I)` (`lines 2422–2425`, partition-function composition order). -/
theorem appC_topological_manipulations (p : PolarizationPair) :
    let I := p.magnetic; let J := p.electric; let K := thirdLabel J I
    (tauOp p).electric = J ∧ (tauOp p).magnetic = K ∧
    (tauOp (sigmaOp p)).electric = I ∧ (tauOp (sigmaOp p)).magnetic = K ∧
    (sigmaOp (tauOp p)).electric = K ∧ (sigmaOp (tauOp p)).magnetic = J ∧
    (tauOp (sigmaOp (tauOp p))).electric = K ∧ (tauOp (sigmaOp (tauOp p))).magnetic = I := by
  obtain ⟨J, I, hne⟩ := p; cases J <;> cases I <;>
    solve | exact absurd rfl hne | simp [tauOp_def, sigmaOp_def, thirdLabel_apply]

/-- Sharp repair of the $D_6^{(I)} \leftrightarrow D_6^{(J)}$ label swap in Appendix C
(`lines 2407–2410, 2426–2427, 2436`): by eq. (4.35), $D_6^{(I)}$ fixes $\overline{L}_I$ and
maps $(L_J, \overline{L}_I) \mapsto (L_K, \overline{L}_I)$, while $D_6^{(J)}$ fixes $L_J$ and
maps $(L_J, \overline{L}_I) \mapsto (L_J, \overline{L}_K)$. -/
theorem appC_repaired_gs2_actions (p : PolarizationPair) :
    let I := p.magnetic; let J := p.electric; let K := thirdLabel J I
    (gs2Perm I • p).electric = K ∧ (gs2Perm I • p).magnetic = I ∧
    (gs2Perm J • p).electric = J ∧ (gs2Perm J • p).magnetic = K ∧
    gs2Perm K • p = sigmaOp p := by
  obtain ⟨J, I, hne⟩ := p; cases J <;> cases I <;> solve
    | exact absurd rfl hne | simp [PolarizationPair.ext_iff, sigmaOp_def, thirdLabel_apply]

/-- Sharp repaired closed bulk–boundary $S_3$ symmetry loops in Appendix C (`line 2436`):
$D_6^{(K)} \sigma$, **$D_6^{(J)} \tau$**, and **$D_6^{(I)} \tau\sigma\tau$** (agreeing with
Sec. 3.4 `line 1080`), together with $T_6 \tau\sigma$ and $\overline{T}_6 \sigma\tau$ on cyclic
polarizations (`so8Minus, sc8Plus, ss8Minus`). -/
theorem appC_repaired_closed_loops (p : PolarizationPair) :
    let I := p.magnetic; let J := p.electric; let K := thirdLabel J I
    gs2Perm K • sigmaOp p = p ∧ gs2Perm J • tauOp p = p ∧
    gs2Perm I • tauOp (sigmaOp (tauOp p)) = p ∧
    ((p = so8Minus ∨ p = sc8Plus ∨ p = ss8Minus) →
      gs3Perm • sigmaOp (tauOp p) = p ∧ gs3BarPerm • tauOp (sigmaOp p) = p) := by
  refine ⟨duality_defect_closure p, ?_, ?_,
    fun hc ↦ (fig1_triality_branch_classification p).1.mp hc⟩
  all_goals (obtain ⟨J, I, hne⟩ := p; cases J <;> cases I; all_goals first
    | exact absurd rfl hne
    | simp [PolarizationPair.ext_iff, tauOp_def, sigmaOp_def, thirdLabel_apply])
end AppendixCBosonicDW
end Papers.arxiv_2411_09674
end
