module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Grabowska, Paweł Korzeb, Kuba
   Krawczyk, "Tulczyjew triple on the Atiyah algebroid with connection", arXiv:2401.01700 (v1),
   https://arxiv.org/abs/2401.01700. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01700.AtiyahReduction

/-!
# Reduced Tulczyjew Triple and Dynamics on the Atiyah Algebroid with Connection

Formalizes Sections 5.4–5.9 (`main.tex` lines 1031–1194) of Grabowska–Korzeb–Krawczyk, *Tulczyjew
triple on the Atiyah algebroid with connection* (`arXiv:2401.01700v1`), under standard Lean axioms:

* **§5.4–§5.6 (`main.tex` L1031–1117)**: Kernel characterization, coisotropic locus `K̃`,
  right `G`-action on `K̃`, `trivTStarDeltaAP`, orbit bijection `muTStarAP` / inverse `jTStarAP`,
  single-valued Tulczyjew map `trivEpsilonAP` (`ε̃_{A(P)}`, Remark 5.5), reduction diagram
  commutativity, double vector bundle morphism cube (`main.tex` L1109–1116), and duality pairing
  compatibility with `κ̃_{A(P)}`.
* **§5.7–§5.8 (`main.tex` L1119–1156)**: Coisotropic locus `L̃`, right `G`-action on `L̃`,
  `trivTStarDeltaAStarP`, orbit bijection `muTStarAStarP` / inverse `jTStarAStarP`, and
  reduced symplectic map `trivEtaAP` (`η̃_{A(P)}`) with reduction diagram commutativity.
* **§5.9 (`main.tex` L1159–1193)**: Reduced Tulczyjew triple diagram `\eqref{xy:triple_on_A(P)}` and
  reduced Lagrangian and Hamiltonian dynamics (`d̃ = ε̃_{A(P)} ∘ dl̃` and `X̃_h = η̃_{A(P)} ∘ dh̃`).
-/

public section

noncomputable section

open Bundle Filter Manifold MulOpposite Set TauCeti VectorField
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2401_01700

section Common

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {EG : Type*} [NormedAddCommGroup EG] [NormedSpace ℝ EG]
  {HG : Type*} [TopologicalSpace HG] {IG : ModelWithCorners ℝ EG HG}
  {G : Type*} [Group G] [TopologicalSpace G] [ChartedSpace HG G] [LieGroup IG ∞ G]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B]
  {P : B → Type*} [TopologicalSpace (TotalSpace G P)] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P]
  [ContMDiffFiberBundle ∞ G P IB IG]

/-! ### Sections 5.4–5.6: Coisotropic locus `K̃`, `T^* A(P)`, and Tulczyjew map `ε̃_{A(P)}` -/

omit [IsManifold IB ∞ B] [ContMDiffFiberBundle ∞ G P IB IG] in
private lemma coad_eq_of_heq {b₁ b₂ : B} (hb : b₁ = b₂)
    {u : CoadjointBundle IG G P b₁} {v : CoadjointBundle IG G P b₂} (h : HEq u v) :
    (u : CoadjointFiber IG G) = (v : CoadjointFiber IG G) := by
  cases hb; exact eq_of_heq h

omit [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Fiberwise kernel of `T̃δ_{A(P)}` (`main.tex` L1036): `V = 0` and `Z = -[Y, X]_𝔤`. -/
theorem trivTDeltaAP_eq_zero_fiber_iff
    (q : TrivDoubleTangent IB IG G P) :
    (q.ttang.2 = 0 ∧ (trivTDeltaAP q).adj₂ = 0) ↔
      (q.ttang.2 = 0 ∧ q.alg₃ = -⁅q.alg₂, q.alg₁⁆) := by
  rcases q with ⟨p, ttang, hbase, X, Y, Z⟩
  have h0 : mkAdjointAt (IG := IG) p hbase 0 = 0 := by
    obtain ⟨⟨b', q₀⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective p
    obtain rfl : ttang.1.1 = b' :=
      hbase.trans (principalProj_homeomorph (G := G) (P := P) ⟨b', q₀⟩)
    rw [mkAdjointAt_homeomorph]; exact AssociatedBundle.mk_zero q₀
  refine and_congr_right fun _ ↦ ?_
  change mkAdjointAt p hbase (⁅Y, X⁆ + Z) = (0 : AdjointBundle IG G P ttang.1.1) ↔
    Z = -⁅Y, X⁆
  rw [← h0, (mkAdjointAt_bijective (IG := IG) p hbase).1.eq_iff,
    add_eq_zero_iff_eq_neg']

/-- Coisotropic submanifold `K̃ ⊆ TrivCotangentTangent` of `{1} × 𝔤`-annihilating covectors
(`main.tex` L1044): `B = -ad^*_X(C)`. -/
@[expose] def coisotropicSubmanifoldK [FiniteDimensional ℝ EG] :
    Set (TrivCotangentTangent IB IG G P) :=
  {r | r.coad₁ = -adDual (IG := IG) r.alg r.coad₂}

omit [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Annihilator characterization of `K̃` (`main.tex` L1039–1045): `r ∈ K̃` iff `r` annihilates every
kernel element `(0, Y, -[Y, X]_𝔤) ∈ ker T̃δ_{A(P)}`. -/
theorem mem_coisotropicSubmanifoldK_iff_annihilates [FiniteDimensional ℝ EG]
    (r : TrivCotangentTangent IB IG G P) :
    r ∈ coisotropicSubmanifoldK (IB := IB) (IG := IG) (G := G) (P := P) ↔
      ∀ Y : GroupLieAlgebra IG G, r.cotang.2 0 + r.coad₁ Y + r.coad₂ (-⁅Y, r.alg⁆) = 0 := by
  let : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  change r.coad₁ = -adDual (IG := IG) r.alg r.coad₂ ↔ _
  constructor
  · intro hr Y
    rw [hr, map_zero, zero_add, neg_apply, adDual_apply, lie_skew r.alg Y]
    ring
  · intro hann
    ext Y
    have hY := hann Y
    rw [map_zero, zero_add, lie_skew r.alg Y] at hY
    simp only [neg_apply, adDual_apply]
    linarith

/-- Right `G`-action on `K̃` (`main.tex` L1055):
`(p, ω, X, -ad^*_X C, C) · g = (p g, ω, Ad_{g⁻¹} X, -(ad_X ∘ Ad_g)^* C, Ad^*_g C)`. -/
instance [FiniteDimensional ℝ EG] :
    MulAction Gᵐᵒᵖ (coisotropicSubmanifoldK (IB := IB) (IG := IG) (G := G) (P := P)) where
  smul g r :=
    ⟨{ point := op (unop g) • r.1.point
       cotang := r.1.cotang
       base_eq := r.1.base_eq.trans (principalProj_op_smul (unop g) r.1.point).symm
       alg := Lie.adjointContinuousLinearMap (I := IG) (unop g)⁻¹ r.1.alg
       coad₁ := -AdDual (IG := IG) (unop g) (adDual (IG := IG) r.1.alg r.1.coad₂)
       coad₂ := AdDual (IG := IG) (unop g) r.1.coad₂ }, by
      change -AdDual (IG := IG) (unop g) (adDual (IG := IG) r.1.alg r.1.coad₂) =
        -adDual (IG := IG) (Lie.adjointContinuousLinearMap (I := IG) (unop g)⁻¹ r.1.alg)
          (AdDual (IG := IG) (unop g) r.1.coad₂)
      rw [AdDual_adDual]⟩
  one_smul r := by
    rcases r with ⟨⟨p, ω₀, hbase, X, B₁, C⟩, hr⟩
    have hr' : B₁ = -adDual (IG := IG) X C := hr
    subst hr'
    apply Subtype.ext
    refine TrivCotangentTangent.ext (one_smul Gᵐᵒᵖ p) rfl ?_ ?_ (AdDual_one C)
    · dsimp only [HSMul.hSMul, SMul.smul]
      simp only [unop_one, inv_one, Lie.adjointContinuousLinearMap_one,
        ContinuousLinearMap.id_apply]
    · dsimp only [HSMul.hSMul, SMul.smul]
      simp only [unop_one, AdDual_one]
  mul_smul g h r := by
    obtain ⟨g, rfl⟩ := MulOpposite.op_surjective g
    obtain ⟨h, rfl⟩ := MulOpposite.op_surjective h
    rcases r with ⟨⟨p, ω₀, hbase, X, B₁, C⟩, hr⟩
    apply Subtype.ext
    refine TrivCotangentTangent.ext (mul_smul (op g) (op h) p) rfl ?_ ?_ (AdDual_mul h g C)
    · dsimp only [HSMul.hSMul, SMul.smul]
      simp only [← op_mul, unop_op, mul_inv_rev, Lie.adjointContinuousLinearMap_mul,
        ContinuousLinearMap.comp_apply]
    · dsimp only [HSMul.hSMul, SMul.smul]
      simp only [← op_mul, unop_op]
      rw [AdDual_mul, AdDual_adDual]

/-- `G`-invariant projection `T̃^*δ_{A(P)} : K̃ → T^*(TB) ×_B ad P ×_B ad^* P` (`main.tex` L1061).
-/
@[expose] def trivTStarDeltaAP [FiniteDimensional ℝ EG]
    (r : coisotropicSubmanifoldK (IB := IB) (IG := IG) (G := G) (P := P)) :
    TrivCotangentAtiyah IB IG G P where
  cotang := r.1.cotang
  adj := mkAdjointAt r.1.point r.1.base_eq r.1.alg
  coad := mkCoadjointAt r.1.point r.1.base_eq r.1.coad₂

omit [ContMDiffFiberBundle ∞ G P IB IG] in
@[simp]
theorem trivTStarDeltaAP_op_smul [FiniteDimensional ℝ EG] (g : G)
    (r : coisotropicSubmanifoldK (IB := IB) (IG := IG) (G := G) (P := P)) :
    trivTStarDeltaAP (op g • r) = trivTStarDeltaAP r := by
  refine TrivCotangentAtiyah.ext rfl ?_ ?_
  · exact mkAdjointAt_op_smul g r.1.point r.1.base_eq r.1.alg
  · exact mkCoadjointAt_op_smul g r.1.point r.1.base_eq r.1.coad₂

/-- Orbit bijection `μ_{T^*A(P)} : K̃ / G ≃ T^*(TB) ×_B ad P ×_B ad^* P` with inverse `j_{T^*A(P)}`
(`main.tex` L1073–1081). -/
def muTStarAP [FiniteDimensional ℝ EG] :
    MulAction.orbitRel.Quotient Gᵐᵒᵖ
        (coisotropicSubmanifoldK (IB := IB) (IG := IG) (G := G) (P := P)) ≃
      TrivCotangentAtiyah IB IG G P where
  toFun q := Quotient.liftOn' q trivTStarDeltaAP fun _ y ⟨g, h⟩ ↦ by
    obtain ⟨g, rfl⟩ := MulOpposite.op_surjective g
    exact h ▸ trivTStarDeltaAP_op_smul g y
  invFun u :=
    let p₀ := baseRefPoint (G := G) (P := P) u.cotang.1.1
    let hb := baseRefPoint_proj (G := G) (P := P) u.cotang.1.1
    let X := Function.surjInv (mkAdjointAt_bijective (IG := IG) p₀ hb).2 u.adj
    let C := Function.surjInv (mkCoadjointAt_bijective (IG := IG) p₀ hb).2 u.coad
    Quotient.mk'' ⟨⟨p₀, u.cotang, hb, X, -adDual (IG := IG) X C, C⟩, rfl⟩
  left_inv q := Quotient.inductionOn' q fun ⟨r, hr⟩ ↦ by
    dsimp only
    simp only [Quotient.liftOn'_mk'', trivTStarDeltaAP]
    let p₀ := baseRefPoint (G := G) (P := P) r.cotang.1.1
    have hb : r.cotang.1.1 = principalProj G P p₀ :=
      baseRefPoint_proj (G := G) (P := P) r.cotang.1.1
    obtain ⟨g, hg⟩ := exists_op_smul_eq_of_proj_eq (p₁ := p₀) (p₂ := r.point)
      (hb.symm.trans r.base_eq)
    let X₀ := Function.surjInv (mkAdjointAt_bijective (IG := IG) p₀ hb).2
      (mkAdjointAt r.point r.base_eq r.alg)
    let C₀ := Function.surjInv (mkCoadjointAt_bijective (IG := IG) p₀ hb).2
      (mkCoadjointAt r.point r.base_eq r.coad₂)
    have hX₀ : mkAdjointAt p₀ hb X₀ = mkAdjointAt r.point r.base_eq r.alg :=
      Function.surjInv_eq (mkAdjointAt_bijective (IG := IG) p₀ hb).2 _
    have hC₀ : mkCoadjointAt p₀ hb C₀ = mkCoadjointAt r.point r.base_eq r.coad₂ :=
      Function.surjInv_eq (mkCoadjointAt_bijective (IG := IG) p₀ hb).2 _
    have hX_eq : Lie.adjointContinuousLinearMap (I := IG) g⁻¹ X₀ = r.alg := by
      apply (mkAdjointAt_bijective (IG := IG) r.point r.base_eq).1
      have hgen : ∀ (p₁ p₂ : ManifoldTotalSpace G P) (hp : p₁ = p₂)
          (e₁ : r.cotang.1.1 = principalProj G P p₁) (e₂ : r.cotang.1.1 = principalProj G P p₂)
          (Y : GroupLieAlgebra IG G),
          mkAdjointAt (IG := IG) p₂ e₂ Y = mkAdjointAt (IG := IG) p₁ e₁ Y := by
        rintro p₁ _ rfl e₁ e₂ Y; cases Subsingleton.elim e₁ e₂; rfl
      rw [hgen (op g • p₀) r.point hg (hb.trans (principalProj_op_smul g p₀).symm) r.base_eq,
        mkAdjointAt_op_smul g p₀ hb X₀, hX₀]
    have hC_eq : AdDual (IG := IG) g C₀ = r.coad₂ := by
      apply (mkCoadjointAt_bijective (IG := IG) r.point r.base_eq).1
      have hgen : ∀ (p₁ p₂ : ManifoldTotalSpace G P) (hp : p₁ = p₂)
          (e₁ : r.cotang.1.1 = principalProj G P p₁) (e₂ : r.cotang.1.1 = principalProj G P p₂)
          (D : StrongDual ℝ (GroupLieAlgebra IG G)),
          mkCoadjointAt (IG := IG) p₂ e₂ D = mkCoadjointAt (IG := IG) p₁ e₁ D := by
        rintro p₁ _ rfl e₁ e₂ D; cases Subsingleton.elim e₁ e₂; rfl
      rw [hgen (op g • p₀) r.point hg (hb.trans (principalProj_op_smul g p₀).symm) r.base_eq,
        mkCoadjointAt_op_smul g p₀ hb C₀, hC₀]
    let r₀ : coisotropicSubmanifoldK (IB := IB) (IG := IG) (G := G) (P := P) :=
      ⟨⟨p₀, r.cotang, hb, X₀, -adDual (IG := IG) X₀ C₀, C₀⟩, rfl⟩
    have hsmul : op g • r₀ = ⟨r, hr⟩ := by
      apply Subtype.ext
      have hr' : r.coad₁ = -adDual (IG := IG) r.alg r.coad₂ := hr
      refine TrivCotangentTangent.ext hg rfl hX_eq ?_ hC_eq
      dsimp only [HSMul.hSMul, SMul.smul, unop_op, r₀]
      rw [AdDual_adDual, hX_eq, hC_eq, ← hr']
    change Quotient.mk'' r₀ = Quotient.mk'' ⟨r, hr⟩
    rw [← hsmul]
    exact (MulAction.orbitRel.Quotient.quotient_smul_eq (g := op g)).symm
  right_inv u := by
    rcases u with ⟨ω₀, X_ad, C_ad⟩
    dsimp only
    simp only [Quotient.liftOn'_mk'', trivTStarDeltaAP]
    let p₀ := baseRefPoint (G := G) (P := P) ω₀.1.1
    have hb : ω₀.1.1 = principalProj G P p₀ := baseRefPoint_proj (G := G) (P := P) ω₀.1.1
    exact TrivCotangentAtiyah.ext rfl
      (Function.surjInv_eq (mkAdjointAt_bijective (IG := IG) p₀ hb).2 X_ad)
      (Function.surjInv_eq (mkCoadjointAt_bijective (IG := IG) p₀ hb).2 C_ad)

/-- Well-defined coadjoint operator on associated bundles:
`adDualBundle [(p, X)]_{ad P} [(p, C)]_{ad^* P} = [(p, ad^*_X C)]_{ad^* P}`. -/
def adDualBundle [FiniteDimensional ℝ EG] {b : B}
    (𝒳 : AdjointBundle IG G P b) (𝒞 : CoadjointBundle IG G P b) :
    CoadjointBundle IG G P b :=
  let p₀ := baseRefPoint (G := G) (P := P) b
  let hb := baseRefPoint_proj (G := G) (P := P) b
  let X := Function.surjInv (mkAdjointAt_bijective (IG := IG) p₀ hb).2 𝒳
  let C := Function.surjInv (mkCoadjointAt_bijective (IG := IG) p₀ hb).2 𝒞
  mkCoadjointAt p₀ hb (adDual (IG := IG) X C)

theorem adDualBundle_mkAt [FiniteDimensional ℝ EG] {b : B}
    (p : ManifoldTotalSpace G P) (hb : b = principalProj G P p)
    (X : GroupLieAlgebra IG G) (C : StrongDual ℝ (GroupLieAlgebra IG G)) :
    adDualBundle (mkAdjointAt p hb X) (mkCoadjointAt p hb C) =
      mkCoadjointAt p hb (adDual (IG := IG) X C) := by
  dsimp only [adDualBundle]
  let p₀ := baseRefPoint (G := G) (P := P) b
  have hb₀ : b = principalProj G P p₀ := baseRefPoint_proj (G := G) (P := P) b
  obtain ⟨g, hg⟩ := exists_op_smul_eq_of_proj_eq (p₁ := p₀) (p₂ := p) (hb₀.symm.trans hb)
  let X₀ := Function.surjInv (mkAdjointAt_bijective (IG := IG) p₀ hb₀).2 (mkAdjointAt p hb X)
  let C₀ := Function.surjInv (mkCoadjointAt_bijective (IG := IG) p₀ hb₀).2 (mkCoadjointAt p hb C)
  have hX₀ := Function.surjInv_eq (mkAdjointAt_bijective (IG := IG) p₀ hb₀).2 (mkAdjointAt p hb X)
  have hC₀ :=
    Function.surjInv_eq (mkCoadjointAt_bijective (IG := IG) p₀ hb₀).2 (mkCoadjointAt p hb C)
  have hX_eq : Lie.adjointContinuousLinearMap (I := IG) g⁻¹ X₀ = X := by
    apply (mkAdjointAt_bijective (IG := IG) p hb).1
    have hgen : ∀ (p₁ p₂ : ManifoldTotalSpace G P) (hp : p₁ = p₂)
        (e₁ : b = principalProj G P p₁) (e₂ : b = principalProj G P p₂)
        (Y : GroupLieAlgebra IG G),
        mkAdjointAt (IG := IG) p₂ e₂ Y = mkAdjointAt (IG := IG) p₁ e₁ Y := by
      rintro p₁ _ rfl e₁ e₂ Y; cases Subsingleton.elim e₁ e₂; rfl
    rw [hgen (op g • p₀) p hg (hb₀.trans (principalProj_op_smul g p₀).symm) hb,
      mkAdjointAt_op_smul g p₀ hb₀ X₀, hX₀]
  have hC_eq : AdDual (IG := IG) g C₀ = C := by
    apply (mkCoadjointAt_bijective (IG := IG) p hb).1
    have hgen : ∀ (p₁ p₂ : ManifoldTotalSpace G P) (hp : p₁ = p₂)
        (e₁ : b = principalProj G P p₁) (e₂ : b = principalProj G P p₂)
        (D : StrongDual ℝ (GroupLieAlgebra IG G)),
        mkCoadjointAt (IG := IG) p₂ e₂ D = mkCoadjointAt (IG := IG) p₁ e₁ D := by
      rintro p₁ _ rfl e₁ e₂ D; cases Subsingleton.elim e₁ e₂; rfl
    rw [hgen (op g • p₀) p hg (hb₀.trans (principalProj_op_smul g p₀).symm) hb,
      mkCoadjointAt_op_smul g p₀ hb₀ C₀, hC₀]
  have hgen : ∀ (p₁ p₂ : ManifoldTotalSpace G P) (hp : p₁ = p₂)
      (e₁ : b = principalProj G P p₁) (e₂ : b = principalProj G P p₂)
      (D : StrongDual ℝ (GroupLieAlgebra IG G)),
      mkCoadjointAt (IG := IG) p₁ e₁ D = mkCoadjointAt (IG := IG) p₂ e₂ D := by
    rintro p₁ _ rfl e₁ e₂ D; cases Subsingleton.elim e₁ e₂; rfl
  rw [← mkCoadjointAt_op_smul g p₀ hb₀ (adDual (IG := IG) X₀ C₀), AdDual_adDual, hX_eq, hC_eq,
    hgen (op g • p₀) p hg (hb₀.trans (principalProj_op_smul g p₀).symm) hb]

/-- Intrinsic dual curvature covector `Ω^*_{(b, u)}(𝒞) ∈ T^*_b B` (`main.tex` L1103, Remark 5.5),
sending `[(p, C)]_{ad^* P}` to `Ω^*_{(p, u)}(C)` independently of `p ∈ P_b`. -/
def PrincipalConnection.dualCurvatureSection (conn : PrincipalConnection IB IG G P)
    {b : B} (u : TangentSpace IB b) (𝒞 : CoadjointBundle IG G P b) :
    TangentSpace IB b →L[ℝ] ℝ :=
  let p₀ := baseRefPoint (G := G) (P := P) b
  let hb := baseRefPoint_proj (G := G) (P := P) b
  let C := Function.surjInv (mkCoadjointAt_bijective (IG := IG) p₀ hb).2 𝒞
  hb.symm ▸ conn.curvatureCoreCovec p₀ (hb ▸ u) C

/-- Remark 5.5 (`main.tex` L1102–1104): `dualCurvatureSection` is independent of the chosen
representative `p ∈ P_b`. -/
theorem PrincipalConnection.dualCurvatureSection_mkAt (conn : PrincipalConnection IB IG G P)
    {b : B} (p : ManifoldTotalSpace G P) (hb : b = principalProj G P p)
    (u : TangentSpace IB b) (C : StrongDual ℝ (GroupLieAlgebra IG G)) :
    conn.dualCurvatureSection u (mkCoadjointAt p hb C) =
      hb.symm ▸ conn.curvatureCoreCovec p (hb ▸ u) C := by
  dsimp only [dualCurvatureSection]
  let p₀ := baseRefPoint (G := G) (P := P) b
  have hb₀ : b = principalProj G P p₀ := baseRefPoint_proj (G := G) (P := P) b
  obtain ⟨g, hg⟩ := exists_op_smul_eq_of_proj_eq (p₁ := p₀) (p₂ := p) (hb₀.symm.trans hb)
  let C₀ := Function.surjInv (mkCoadjointAt_bijective (IG := IG) p₀ hb₀).2 (mkCoadjointAt p hb C)
  have hC₀ :=
    Function.surjInv_eq (mkCoadjointAt_bijective (IG := IG) p₀ hb₀).2 (mkCoadjointAt p hb C)
  have hC_eq : AdDual (IG := IG) g C₀ = C := by
    apply (mkCoadjointAt_bijective (IG := IG) p hb).1
    have hgen : ∀ (p₁ p₂ : ManifoldTotalSpace G P) (hp : p₁ = p₂)
        (e₁ : b = principalProj G P p₁) (e₂ : b = principalProj G P p₂)
        (D : StrongDual ℝ (GroupLieAlgebra IG G)),
        mkCoadjointAt (IG := IG) p₂ e₂ D = mkCoadjointAt (IG := IG) p₁ e₁ D := by
      rintro p₁ _ rfl e₁ e₂ D; cases Subsingleton.elim e₁ e₂; rfl
    rw [hgen (op g • p₀) p hg (hb₀.trans (principalProj_op_smul g p₀).symm) hb,
      mkCoadjointAt_op_smul g p₀ hb₀ C₀, hC₀]
  ext w
  have heq_smul := conn.curvatureCoreCovec_op_smul g p₀ (hb₀ ▸ u) (hb₀ ▸ w) C₀
  have hcast_eval : ∀ (b₁ b₂ : B) (e : b₁ = b₂) (α : TangentSpace IB b₂ →L[ℝ] ℝ)
      (z : TangentSpace IB b₁), (e.symm ▸ α) z = α (e ▸ z) := by rintro b₁ _ rfl α z; rfl
  rw [hcast_eval _ _ hb₀ _ w, hcast_eval _ _ hb _ w, ← heq_smul, hC_eq]
  have hgen : ∀ (p₁ p₂ : ManifoldTotalSpace G P) (hp : p₁ = p₂)
      (e₁ : b = principalProj G P p₁) (e₂ : b = principalProj G P p₂),
      conn.curvatureCoreCovec p₁ (e₁ ▸ u) C (e₁ ▸ w) =
        conn.curvatureCoreCovec p₂ (e₂ ▸ u) C (e₂ ▸ w) := by
    rintro p₁ _ rfl e₁ e₂; cases Subsingleton.elim e₁ e₂; rfl
  have he₁ : b = principalProj G P (op g • p₀) := hb₀.trans (principalProj_op_smul g p₀).symm
  have htr : ∀ (z : TangentSpace IB b),
      (principalProj_op_smul g p₀).symm ▸ (hb₀ ▸ z) = he₁ ▸ z := by
    intro z
    have hgen2 : ∀ (b₁ b₂ b₃ : B) (a₁ : b₁ = b₂) (a₂ : b₃ = b₂) (a₃ : b₁ = b₃)
        (x : TangentSpace IB b₁), a₂.symm ▸ (a₁ ▸ x) = a₃ ▸ x := by
      rintro b₁ _ _ rfl rfl a₃ x; cases a₃; rfl
    exact hgen2 _ _ _ hb₀ (principalProj_op_smul g p₀) he₁ z
  rw [htr u, htr w]
  exact hgen (op g • p₀) p hg he₁ hb

/-- **Trivialized Tulczyjew map on the Atiyah algebroid (`ε̃_{A(P)}`, `main.tex` L1097–1100)**:
`(ω, 𝒳, 𝒞) ↦ (α_B⁻¹(ω) ˙- Ω^*_{(b, π_{TB}(ω))}(𝒞), 𝒞, -ad^*_𝒳(𝒞))`. -/
@[expose] def PrincipalConnection.trivEpsilonAP [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (u : TrivCotangentAtiyah IB IG G P) : TrivTangentDualAtiyah IB IG G P :=
  let hα : (tulczyjewAlphaInv IB u.cotang).1.1 = u.cotang.1.1 :=
    (congrArg TotalSpace.proj (tulczyjewAlphaInv_proj IB u.cotang)).trans
      (xiTStarM_proj IB u.cotang)
  let η : TangentSpace IB (tulczyjewAlphaInv IB u.cotang).1.1 →L[ℝ] ℝ :=
    hα.symm ▸ conn.dualCurvatureSection
      ((congrArg TotalSpace.proj (piTM_apply IB u.cotang)) ▸ (piTM IB u.cotang).2) u.coad
  let ttc := tangentCotangentCoreSub IB (tulczyjewAlphaInv IB u.cotang) η
  let hsub : ttc.1.1 = u.cotang.1.1 :=
    (congrArg TotalSpace.proj
      (tangentCotangentCoreSub_proj IB (tulczyjewAlphaInv IB u.cotang) η)).trans hα
  { ttcot := ttc
    coad₁ := hsub.symm ▸ u.coad
    coad₂ := hsub.symm ▸ (-adDualBundle u.adj u.coad) }

/-- **Commutativity of the Tulczyjew reduction square (`main.tex` L1090–1099)**:
`T̃δ_{A^*(P)} ∘ α̃_P⁻¹|_{K̃} = ε̃_{A(P)} ∘ T̃^*δ_{A(P)}`. -/
theorem PrincipalConnection.trivTDeltaAStarP_trivAlphaPInv_eq_trivEpsilonAP
    [FiniteDimensional ℝ EG] (conn : PrincipalConnection IB IG G P)
    (r : coisotropicSubmanifoldK (IB := IB) (IG := IG) (G := G) (P := P)) :
    trivTDeltaAStarP (conn.trivAlphaPInv r.1) =
      conn.trivEpsilonAP (trivTStarDeltaAP r) := by
  rcases r with ⟨⟨p, ⟨⟨b, v₀⟩, ωv⟩, hbase, X, B₁, C⟩, hr⟩
  have hr' : B₁ = -adDual (IG := IG) X C := hr
  subst hr'
  dsimp only at hbase
  let ω₀ : CotangentBundle IB.tangent (TangentBundle IB B) := ⟨⟨b, v₀⟩, ωv⟩
  let e₁ : (tulczyjewAlphaInv IB ω₀).1.1 = b :=
    (congrArg TotalSpace.proj (tulczyjewAlphaInv_proj IB ω₀)).trans (xiTStarM_proj IB ω₀)
  let e₂ : (tulczyjewAlphaInv IB ω₀).1.1 = principalProj G P p := e₁.trans hbase
  let e₃ : (piTM IB ω₀).1 = b := congrArg TotalSpace.proj (piTM_apply IB ω₀)
  let e₄ : (piTM IB ω₀).1 = principalProj G P p := e₃.trans hbase
  have hcurv : (e₂.symm ▸ conn.curvatureCoreCovec p (e₄ ▸ (piTM IB ω₀).2) C) =
      (e₁.symm ▸ conn.dualCurvatureSection (e₃ ▸ (piTM IB ω₀).2)
        (mkCoadjointAt p hbase C)) := by
    rw [conn.dualCurvatureSection_mkAt p hbase]
    have hgen : ∀ (b₁ b₂ b₃ : B) (a₁ : b₁ = b₂) (a₂ : b₁ = b₃) (a₃ : b₂ = b₃)
        (f : TangentSpace IB b₃ →L[ℝ] ℝ),
        (a₂.symm ▸ f) = (a₁.symm ▸ (a₃.symm ▸ f)) := by
      rintro b₁ _ _ rfl rfl a₃ f; cases a₃; rfl
    have hu : (e₄ ▸ (piTM IB ω₀).2) = (hbase ▸ (e₃ ▸ (piTM IB ω₀).2)) := by
      have hgenu : ∀ (b₁ b₂ b₃ : B) (a₁ : b₁ = b₂) (a₂ : b₁ = b₃) (a₃ : b₂ = b₃)
          (w : TangentSpace IB b₁), (a₂ ▸ w) = (a₃ ▸ (a₁ ▸ w)) := by
        rintro b₁ _ _ rfl rfl a₃ w; cases a₃; rfl
      exact hgenu _ _ _ e₃ e₄ hbase _
    rw [hu]
    exact hgen _ _ _ e₁ e₂ hbase _
  have httc :
      (trivTDeltaAStarP (conn.trivAlphaPInv ⟨p, ω₀, hbase, X, -adDual (IG := IG) X C, C⟩)).ttcot =
      (conn.trivEpsilonAP (trivTStarDeltaAP
        ⟨⟨p, ω₀, hbase, X, -adDual (IG := IG) X C, C⟩, hr⟩)).ttcot :=
    congrArg (tangentCotangentCoreSub IB (tulczyjewAlphaInv IB ω₀)) hcurv
  have hcoad_cast : ∀ (ttc₁ ttc₂ : TangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B))
      (ht : ttc₁ = ttc₂) (a₁ : ttc₁.1.1 = principalProj G P p) (a₂ : ttc₂.1.1 = b)
      (D : StrongDual ℝ (GroupLieAlgebra IG G)),
      HEq (mkCoadjointAt (IG := IG) p a₁ D) (a₂.symm ▸ mkCoadjointAt (IG := IG) p hbase D) := by
    rintro ttc₁ _ rfl a₁ a₂ D
    have hgen : ∀ (b₁ : B) (c₂ : b₁ = b) (c₁ : b₁ = principalProj G P p),
        mkCoadjointAt (IG := IG) p c₁ D = c₂.symm ▸ mkCoadjointAt (IG := IG) p hbase D := by
      rintro _ rfl c₁; cases Subsingleton.elim c₁ hbase; rfl
    exact heq_of_eq (hgen _ a₂ a₁)
  let hsub₁ : (trivTDeltaAStarP
      (conn.trivAlphaPInv ⟨p, ω₀, hbase, X, -adDual (IG := IG) X C, C⟩)).ttcot.1.1 =
      principalProj G P p :=
    (congrArg TotalSpace.proj (tangentCotangentCoreSub_proj IB (tulczyjewAlphaInv IB ω₀) _)).trans
      e₂
  let hsub₂ : (conn.trivEpsilonAP (trivTStarDeltaAP
      ⟨⟨p, ω₀, hbase, X, -adDual (IG := IG) X C, C⟩, hr⟩)).ttcot.1.1 = b :=
    (congrArg TotalSpace.proj (tangentCotangentCoreSub_proj IB (tulczyjewAlphaInv IB ω₀) _)).trans
      e₁
  refine TrivTangentDualAtiyah.ext httc
    (coad_eq_of_heq (IG := IG) (G := G) (P := P) (congrArg (fun x ↦ x.1.1) httc)
      (hcoad_cast _ _ httc hsub₁ hsub₂ C)) ?_
  have hc₂ : mkCoadjointAt p hsub₁
      (-adDual (IG := IG) X C + adDual (IG := IG) X C - adDual (IG := IG) X C) =
      mkCoadjointAt p hsub₁ (-adDual (IG := IG) X C) := by
    rw [neg_add_cancel, zero_sub]
  have hd₂ : hsub₂.symm ▸ (-adDualBundle (mkAdjointAt p hbase X) (mkCoadjointAt p hbase C)) =
      hsub₂.symm ▸ mkCoadjointAt p hbase (-adDual (IG := IG) X C) := by
    rw [adDualBundle_mkAt, ← mkCoadjointAt_neg]
  exact coad_eq_of_heq (congrArg (fun x ↦ x.1.1) httc)
    ((heq_of_eq hc₂).trans
      ((hcoad_cast _ _ httc hsub₁ hsub₂ (-adDual (IG := IG) X C)).trans (heq_of_eq hd₂.symm)))

/-- **Double vector bundle morphism diagram of `ε̃_{A(P)}` (`main.tex` L1109–1116)**:
`ε̃_{A(P)}` covers the identity on `T^*B ⊕_B ad^* P` along the primary/secondary dual projections
and covers the anchor `ρ̃_{A(P)} = pr_1` along `Tπ_B ∘ pr_1`. -/
theorem PrincipalConnection.trivEpsilonAP_dvb_comm [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (u : TrivCotangentAtiyah IB IG G P) :
    (⟨tauTStarM IB (conn.trivEpsilonAP u).ttcot,
        (congrArg TotalSpace.proj (tauTStarM_apply IB (conn.trivEpsilonAP u).ttcot)).symm ▸
          (conn.trivEpsilonAP u).coad₁⟩ :
      TrivDualAtiyah IB IG G P) =
      ⟨xiTStarM IB u.cotang, (xiTStarM_proj IB u.cotang).symm ▸ u.coad⟩ ∧
    tangentPiM IB (conn.trivEpsilonAP u).ttcot =
      trivAtiyahAnchor
        (⟨piTM IB u.cotang,
          (congrArg TotalSpace.proj (piTM_apply IB u.cotang)).symm ▸ u.adj⟩ :
          TrivAtiyah IB IG G P) := by
  have h1 : tauTStarM IB (conn.trivEpsilonAP u).ttcot = xiTStarM IB u.cotang :=
    (tauTStarM_tangentCotangentCoreSub IB (tulczyjewAlphaInv IB u.cotang) _).trans
      (tauTStarM_tulczyjewAlphaInv IB u.cotang)
  refine ⟨TrivDualAtiyah.ext h1 ?_, ?_⟩
  · have hgen : ∀ (b₁ b₂ b₃ : B) (e₁ : b₁ = b₂) (e₂ : b₁ = b₃) (e₃ : b₃ = b₂)
        (x : CoadjointBundle IG G P b₂),
        HEq (e₂ ▸ (e₁.symm ▸ x)) (e₃.symm ▸ x) := by
      rintro b₁ _ _ rfl rfl e₃ x; cases e₃; rfl
    exact coad_eq_of_heq (congrArg TotalSpace.proj h1)
      (hgen (conn.trivEpsilonAP u).ttcot.1.1 u.cotang.1.1
        (tauTStarM IB (conn.trivEpsilonAP u).ttcot).1
        ((congrArg TotalSpace.proj
          (tangentCotangentCoreSub_proj IB (tulczyjewAlphaInv IB u.cotang) _)).trans
          ((congrArg TotalSpace.proj (tulczyjewAlphaInv_proj IB u.cotang)).trans
            (xiTStarM_proj IB u.cotang)))
        (congrArg TotalSpace.proj (tauTStarM_apply IB (conn.trivEpsilonAP u).ttcot)).symm
        (congrArg TotalSpace.proj h1).symm u.coad)
  · exact (tangentPiM_tangentCotangentCoreSub IB (tulczyjewAlphaInv IB u.cotang) _).trans
      (tangentPiM_tulczyjewAlphaInv IB u.cotang)

/-- **Duality pairing compatibility between `ε̃_{A(P)}` and `κ̃_{A(P)}` (`main.tex` L1116)**:
whenever `u_T ~_{κ̃_{A(P)}} u_T'` with compatible base tangent vectors, the Atiyah-reduced
tangent-cotangent pairing of `ε̃_{A(P)}(u_C)` with `u_T'` equals the canonical pairing of `u_C`
with `u_T`. -/
theorem PrincipalConnection.trivEpsilonAP_pairing_trivKappaAPRel
    [FiniteDimensional ℝ EG] (conn : PrincipalConnection IB IG G P)
    (u_C : TrivCotangentAtiyah IB IG G P)
    (u_T u_T' : TrivTangentAtiyah IB IG G P)
    (hκ : conn.trivKappaAPRel u_T u_T')
    (hbase : u_C.cotang.1 = tauTM IB u_T.ttang)
    (hadj : ((congrArg TotalSpace.proj hbase).trans
      (congrArg TotalSpace.proj (tauTM_apply IB u_T.ttang))).symm ▸ u_T.adj₁ = u_C.adj)
    (hproj_eq : (conn.trivEpsilonAP u_C).ttcot.1.1 = u_T'.ttang.1.1 := by
      obtain ⟨q, rfl, rfl⟩ := hκ
      dsimp only [PrincipalConnection.trivEpsilonAP, trivTDeltaAP, PrincipalConnection.trivKappaP]
      exact (((congrArg TotalSpace.proj (tangentCotangentCoreSub_proj IB _ _)).trans
        ((congrArg TotalSpace.proj (tulczyjewAlphaInv_proj IB _)).trans
          (xiTStarM_proj IB _))).trans
        ((congrArg TotalSpace.proj hbase).trans
          (congrArg TotalSpace.proj (tauTM_apply IB q.ttang)))).trans
        (canonicalFlip_proj_proj IB q.ttang).symm) :
    tangentCotangentPairing IB (conn.trivEpsilonAP u_C).ttcot u_T'.ttang +
      adjointCoadjointPairing (IG := IG) (G := G) (P := P)
        (conn.trivEpsilonAP u_C).coad₁ (hproj_eq.symm ▸ u_T'.adj₂) +
      adjointCoadjointPairing (IG := IG) (G := G) (P := P)
        (conn.trivEpsilonAP u_C).coad₂ (hproj_eq.symm ▸ u_T'.adj₁) =
    u_C.cotang.2 ((hbase.trans (tauTM_apply IB u_T.ttang)).symm ▸ u_T.ttang.2) +
      adjointCoadjointPairing (IG := IG) (G := G) (P := P)
        u_C.coad (((congrArg TotalSpace.proj hbase).trans
          (congrArg TotalSpace.proj (tauTM_apply IB u_T.ttang))).symm ▸ u_T.adj₂) := by
  let : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  obtain ⟨⟨p, ⟨⟨b, v₁⟩, V⟩, hb_p, X, Y, Z⟩, rfl, rfl⟩ := hκ
  rcases u_C with ⟨⟨⟨b', v₁'⟩, ωv⟩, X_ad, C_ad⟩
  have hb_eq : b' = b := (congrArg TotalSpace.proj hbase).trans
    (congrArg TotalSpace.proj (tauTM_apply IB ⟨⟨b, v₁⟩, V⟩))
  subst b'
  have hv_eq : v₁' = v₁ := TotalSpace.mk_inj.mp (hbase.trans (tauTM_apply IB ⟨⟨b, v₁⟩, V⟩))
  subst v₁'
  have hadj' : mkAdjointAt p hb_p X = X_ad := by
    have hgen : ∀ (b' : B) (hb' : b' = b) (e : b = b') (x : AdjointBundle IG G P b'),
        hb' ▸ x = mkAdjointAt p hb_p X → (e ▸ x) = X_ad → mkAdjointAt p hb_p X = X_ad := by
      rintro _ rfl e x rfl rfl; cases e; rfl
    exact hgen _ rfl
      ((congrArg TotalSpace.proj hbase).trans
        (congrArg TotalSpace.proj (tauTM_apply IB
          (trivTDeltaAP ⟨p, ⟨⟨b, v₁⟩, V⟩, hb_p, X, Y, Z⟩).ttang))).symm
      _ rfl hadj
  subst hadj'
  obtain ⟨C, rfl⟩ := (mkCoadjointAt_bijective (IG := IG) p hb_p).2 C_ad
  have hr_K : ({ point := p
                 cotang := ⟨⟨b, v₁⟩, ωv⟩
                 base_eq := hb_p
                 alg := X
                 coad₁ := -adDual (IG := IG) X C
                 coad₂ := C } : TrivCotangentTangent IB IG G P) ∈
      coisotropicSubmanifoldK (IB := IB) (IG := IG) (G := G) (P := P) := rfl
  have heps_eq :
      conn.trivEpsilonAP ⟨⟨⟨b, v₁⟩, ωv⟩, mkAdjointAt p hb_p X, mkCoadjointAt p hb_p C⟩ =
        trivTDeltaAStarP
          (conn.trivAlphaPInv ⟨p, ⟨⟨b, v₁⟩, ωv⟩, hb_p, X, -adDual (IG := IG) X C, C⟩) :=
    (conn.trivTDeltaAStarP_trivAlphaPInv_eq_trivEpsilonAP ⟨_, hr_K⟩).symm
  set r₀ : TrivCotangentTangent IB IG G P := ⟨p, ⟨⟨b, v₁⟩, ωv⟩, hb_p, X, -adDual (IG := IG) X C, C⟩
  set q₀ := conn.trivAlphaPInv r₀
  have hα_q₀ : conn.trivAlphaP q₀ = r₀ := conn.trivAlphaP_right_inv r₀
  have hq₀_pt : q₀.point = p := rfl
  have hq₀_coad : q₀.coad = C := rfl
  have hq₀_alg : q₀.alg = X := rfl
  have hq₀_dot : q₀.coadDot = 0 := neg_add_cancel (adDual (IG := IG) X C)
  have hpi_q₀ : tangentPiM IB q₀.ttcot = ⟨b, v₁⟩ :=
    ((tangentPiM_tangentCotangentCoreSub IB (tulczyjewAlphaInv IB r₀.cotang) _).trans
      (tangentPiM_tulczyjewAlphaInv IB r₀.cotang)).trans (piTM_apply IB r₀.cotang)
  have hq₀_eq : (⟨p, q₀.ttcot, q₀.base_eq, C, X, 0⟩ : TrivTangentCotangent IB IG G P) = q₀ :=
    TrivTangentCotangent.ext rfl rfl rfl rfl hq₀_dot.symm
  have hvtilde_eq :
      (⟨p, ⟨tangentPiM IB q₀.ttcot, hpi_q₀.symm ▸ V⟩,
        (tangentPiM_proj IB q₀.ttcot).trans q₀.base_eq, X, Y, Z⟩ :
        TrivDoubleTangent IB IG G P) =
      ⟨p, ⟨⟨b, v₁⟩, V⟩, hb_p, X, Y, Z⟩ := by
    refine TrivDoubleTangent.ext rfl ?_ rfl rfl rfl
    have hgen : ∀ (z₁ z₂ : TangentBundle IB B) (hz : z₁ = z₂) (v : TangentSpace IB.tangent z₂),
        (⟨z₁, hz.symm ▸ v⟩ : TangentBundle IB.tangent (TangentBundle IB B)) = ⟨z₂, v⟩ := by
      rintro z₁ _ rfl v; rfl
    exact hgen _ _ hpi_q₀ V
  have hpair_base :
      ((tulczyjewAlpha IB q₀.ttcot).2 ((tulczyjewAlpha_proj IB q₀.ttcot).symm ▸ (hpi_q₀.symm ▸ V)) +
        (((tangentPiM_proj IB q₀.ttcot).trans q₀.base_eq).symm ▸
          conn.curvatureCoreCovec p (((tangentPiM_proj IB q₀.ttcot).trans q₀.base_eq) ▸
            (tangentPiM IB q₀.ttcot).2) C)
          (mfderiv IB.tangent IB (Bundle.TotalSpace.proj : TangentBundle IB B → B)
            (tangentPiM IB q₀.ttcot) (hpi_q₀.symm ▸ V))) +
        (conn.trivAlphaP ⟨p, q₀.ttcot, q₀.base_eq, C, X, 0⟩).coad₁ Y +
        (conn.trivAlphaP ⟨p, q₀.ttcot, q₀.base_eq, C, X, 0⟩).coad₂ Z =
      tangentCotangentPairing IB q₀.ttcot
          (conn.trivKappaP ⟨p, ⟨tangentPiM IB q₀.ttcot, hpi_q₀.symm ▸ V⟩,
            (tangentPiM_proj IB q₀.ttcot).trans q₀.base_eq, X, Y, Z⟩).ttang +
        C (conn.trivKappaP ⟨p, ⟨tangentPiM IB q₀.ttcot, hpi_q₀.symm ▸ V⟩,
            (tangentPiM_proj IB q₀.ttcot).trans q₀.base_eq, X, Y, Z⟩).alg₃ +
        (0 : StrongDual ℝ (GroupLieAlgebra IG G))
          (conn.trivKappaP ⟨p, ⟨tangentPiM IB q₀.ttcot, hpi_q₀.symm ▸ V⟩,
            (tangentPiM_proj IB q₀.ttcot).trans q₀.base_eq, X, Y, Z⟩).alg₁ :=
    conn.trivAlphaP_pairing p q₀.ttcot q₀.base_eq (hpi_q₀.symm ▸ V) C 0 X Y Z
  have hcot_eval :
      (tulczyjewAlpha IB q₀.ttcot).2 ((tulczyjewAlpha_proj IB q₀.ttcot).symm ▸ (hpi_q₀.symm ▸ V)) +
      (((tangentPiM_proj IB q₀.ttcot).trans q₀.base_eq).symm ▸
        conn.curvatureCoreCovec p (((tangentPiM_proj IB q₀.ttcot).trans q₀.base_eq) ▸
          (tangentPiM IB q₀.ttcot).2) C)
        (mfderiv IB.tangent IB (Bundle.TotalSpace.proj : TangentBundle IB B → B)
          (tangentPiM IB q₀.ttcot) (hpi_q₀.symm ▸ V)) = ωv V := by
    have hcot : (conn.trivAlphaP q₀).cotang = r₀.cotang :=
      congrArg TrivCotangentTangent.cotang hα_q₀
    let η_q₀ : TangentSpace IB (tulczyjewAlpha IB q₀.ttcot).1.1 →L[ℝ] ℝ :=
      ((congrArg TotalSpace.proj (tulczyjewAlpha_proj IB q₀.ttcot)).trans
        ((tangentPiM_proj IB q₀.ttcot).trans q₀.base_eq)).symm ▸
          conn.curvatureCoreCovec p
            (((tangentPiM_proj IB q₀.ttcot).trans q₀.base_eq) ▸ (tangentPiM IB q₀.ttcot).2) C
    let w_α : TangentSpace IB.tangent (tulczyjewAlpha IB q₀.ttcot).1 :=
      (tulczyjewAlpha_proj IB q₀.ttcot).symm ▸ (hpi_q₀.symm ▸ V)
    have happ := cotangentTangentCoreAdd_snd_apply IB (tulczyjewAlpha IB q₀.ttcot) η_q₀ w_α
    have hlhs : (conn.trivAlphaP q₀).cotang.2 ((congrArg TotalSpace.proj hcot).symm ▸ V) =
        ωv V := by
      have hgen : ∀ (c₁ c₂ : CotangentBundle IB.tangent (TangentBundle IB B)) (hc : c₁ = c₂)
          (v : TangentSpace IB.tangent c₂.1),
          c₁.2 ((congrArg TotalSpace.proj hc).symm ▸ v) = c₂.2 v := by
        rintro c₁ _ rfl v; rfl
      exact hgen _ _ hcot V
    have hvec_eq : ((congrArg TotalSpace.proj hcot).symm ▸ V) = w_α := by
      have hgen : ∀ (z₁ z₂ z₃ : TangentBundle IB B) (e₁ : z₁ = z₂) (e₂ : z₂ = z₃) (e₃ : z₁ = z₃)
          (v : TangentSpace IB.tangent z₃), (e₃.symm ▸ v) = (e₁.symm ▸ (e₂.symm ▸ v)) := by
        rintro z₁ _ _ rfl rfl e₃ v; cases e₃; rfl
      exact hgen _ _ _
        ((cotangentTangentCoreAdd_proj IB (tulczyjewAlpha IB q₀.ttcot) η_q₀).trans
          (tulczyjewAlpha_proj IB q₀.ttcot))
        hpi_q₀ (congrArg TotalSpace.proj hcot) V
    have hcurv_eq :
        η_q₀ (mfderiv IB.tangent IB (Bundle.TotalSpace.proj : TangentBundle IB B → B)
          (tulczyjewAlpha IB q₀.ttcot).1 w_α) =
        (((tangentPiM_proj IB q₀.ttcot).trans q₀.base_eq).symm ▸
          conn.curvatureCoreCovec p
            (((tangentPiM_proj IB q₀.ttcot).trans q₀.base_eq) ▸ (tangentPiM IB q₀.ttcot).2) C)
          (mfderiv IB.tangent IB (Bundle.TotalSpace.proj : TangentBundle IB B → B)
            (tangentPiM IB q₀.ttcot) (hpi_q₀.symm ▸ V)) := by
      have hgen : ∀ (z₁ z₂ : TangentBundle IB B) (hz : z₁ = z₂) (b₀ : B) (hb : z₂.1 = b₀)
          (f : TangentSpace IB b₀ →L[ℝ] ℝ) (w : TangentSpace IB.tangent z₂),
          (((congrArg TotalSpace.proj hz).trans hb).symm ▸ f)
            (mfderiv IB.tangent IB (Bundle.TotalSpace.proj : TangentBundle IB B → B)
              z₁ (hz.symm ▸ w)) =
          (hb.symm ▸ f) (mfderiv IB.tangent IB (Bundle.TotalSpace.proj : TangentBundle IB B → B)
            z₂ w) := by
        rintro z₁ _ rfl b₀ hb f w; rfl
      exact hgen _ _ (tulczyjewAlpha_proj IB q₀.ttcot) (principalProj G P p)
        ((tangentPiM_proj IB q₀.ttcot).trans q₀.base_eq) _ (hpi_q₀.symm ▸ V)
    have happ' : (conn.trivAlphaP q₀).cotang.2 w_α =
        (tulczyjewAlpha IB q₀.ttcot).2 w_α +
          η_q₀ (mfderiv IB.tangent IB (Bundle.TotalSpace.proj : TangentBundle IB B → B)
            (tulczyjewAlpha IB q₀.ttcot).1 w_α) := happ
    exact (congrArg (fun x ↦ (tulczyjewAlpha IB q₀.ttcot).2 w_α + x) hcurv_eq.symm).trans
      (happ'.symm.trans ((congrArg (conn.trivAlphaP q₀).cotang.2 hvec_eq.symm).trans hlhs))
  rw [hq₀_eq, hvtilde_eq, hα_q₀, hcot_eval] at hpair_base
  have hpair_mkAt : ∀ (p' : ManifoldTotalSpace G P) {b₁ : B}
      (e₁ e₂ : b₁ = principalProj G P p')
      (D : StrongDual ℝ (GroupLieAlgebra IG G)) (W : GroupLieAlgebra IG G),
      adjointCoadjointPairing (IG := IG) (G := G) (P := P)
        (mkCoadjointAt p' e₁ D) (mkAdjointAt p' e₂ W) = D W := by
    intro p' b₁ e₁ e₂ D W
    obtain ⟨⟨b_p, q_p⟩, rfl⟩ := (ManifoldTotalSpace.homeomorph G P).surjective p'
    obtain rfl : b₁ = b_p :=
      e₁.trans (principalProj_homeomorph (G := G) (P := P) ⟨b_p, q_p⟩)
    rw [mkCoadjointAt_homeomorph, mkAdjointAt_homeomorph, adjointCoadjointPairing_mk]
  have hgoal_lhs :
      ∀ (d : TrivTangentDualAtiyah IB IG G P)
        (hd : d = trivTDeltaAStarP q₀)
        (hp_eq : d.ttcot.1.1 = (canonicalFlip IB ⟨⟨b, v₁⟩, V⟩).1.1),
        tangentCotangentPairing IB d.ttcot (canonicalFlip IB ⟨⟨b, v₁⟩, V⟩) +
          adjointCoadjointPairing (IG := IG) (G := G) (P := P) d.coad₁
            (hp_eq.symm ▸ (trivTDeltaAP (conn.trivKappaP ⟨p, ⟨⟨b, v₁⟩, V⟩, hb_p, X, Y, Z⟩)).adj₂) +
          adjointCoadjointPairing (IG := IG) (G := G) (P := P) d.coad₂
            (hp_eq.symm ▸ (trivTDeltaAP (conn.trivKappaP ⟨p, ⟨⟨b, v₁⟩, V⟩, hb_p, X, Y, Z⟩)).adj₁) =
        tangentCotangentPairing IB q₀.ttcot (canonicalFlip IB ⟨⟨b, v₁⟩, V⟩) +
          C (⁅X, Y⁆ + (conn.trivKappaP ⟨p, ⟨⟨b, v₁⟩, V⟩, hb_p, X, Y, Z⟩).alg₃) +
          (-adDual (IG := IG) X C) Y := by
    rintro _ rfl hp_eq
    have hp_eq' : q₀.ttcot.1.1 = (canonicalFlip IB ⟨⟨b, v₁⟩, V⟩).1.1 := hp_eq
    let hq₀_base : q₀.ttcot.1.1 = principalProj G P p :=
      q₀.base_eq.trans (congrArg (principalProj G P) hq₀_pt)
    have hcast_mk : ∀ (b₁ b₂ : B) (e : b₁ = b₂) (e₁ : b₂ = principalProj G P p)
        (W : GroupLieAlgebra IG G),
        (e.symm ▸ mkAdjointAt p e₁ W : AdjointBundle IG G P b₁) =
        mkAdjointAt p (e.trans e₁) W := by
      rintro b₁ _ rfl e₁ W; rfl
    have hterm1 :
        adjointCoadjointPairing (IG := IG) (G := G) (P := P)
          (mkCoadjointAt p hq₀_base C)
          (hp_eq'.symm ▸ mkAdjointAt p ((canonicalFlip_proj_proj IB ⟨⟨b, v₁⟩, V⟩).trans hb_p)
            (⁅X, Y⁆ + (conn.trivKappaP ⟨p, ⟨⟨b, v₁⟩, V⟩, hb_p, X, Y, Z⟩).alg₃)) =
        C (⁅X, Y⁆ + (conn.trivKappaP ⟨p, ⟨⟨b, v₁⟩, V⟩, hb_p, X, Y, Z⟩).alg₃) :=
      (congrArg (adjointCoadjointPairing (mkCoadjointAt p hq₀_base C))
        (hcast_mk _ _ hp_eq' _ _)).trans (hpair_mkAt p hq₀_base _ C _)
    have hterm2 :
        adjointCoadjointPairing (IG := IG) (G := G) (P := P)
          (mkCoadjointAt p hq₀_base (q₀.coadDot - adDual (IG := IG) X C))
          (hp_eq'.symm ▸ mkAdjointAt p ((canonicalFlip_proj_proj IB ⟨⟨b, v₁⟩, V⟩).trans hb_p) Y) =
        (-adDual (IG := IG) X C) Y := by
      rw [hq₀_dot, zero_sub]
      exact (congrArg
        (adjointCoadjointPairing (mkCoadjointAt p hq₀_base (-adDual (IG := IG) X C)))
        (hcast_mk _ _ hp_eq' _ Y)).trans (hpair_mkAt p hq₀_base _ (-adDual (IG := IG) X C) Y)
    exact congrArg₂ (· + ·)
      (congrArg (tangentCotangentPairing IB q₀.ttcot (canonicalFlip IB ⟨⟨b, v₁⟩, V⟩) + ·) hterm1)
      hterm2
  have hrhs_v :
      (⟨⟨b, v₁⟩, ωv⟩ : CotangentBundle IB.tangent (TangentBundle IB B)).2
        ((hbase.trans (tauTM_apply IB
          (trivTDeltaAP ⟨p, ⟨⟨b, v₁⟩, V⟩, hb_p, X, Y, Z⟩).ttang)).symm ▸
          (trivTDeltaAP ⟨p, ⟨⟨b, v₁⟩, V⟩, hb_p, X, Y, Z⟩).ttang.2) =
      ωv V := by
    have hgen : ∀ (z₂ : TangentBundle IB B) (hz : z₂ = ⟨b, v₁⟩) (e : z₂ = ⟨b, v₁⟩)
        (v : TangentSpace IB.tangent z₂),
        ωv (e ▸ v) = ωv (hz ▸ v) := by
      rintro z₂ hz e v; cases Subsingleton.elim e hz; rfl
    exact hgen (trivTDeltaAP ⟨p, ⟨⟨b, v₁⟩, V⟩, hb_p, X, Y, Z⟩).ttang.1 rfl
      (hbase.trans (tauTM_apply IB (trivTDeltaAP ⟨p, ⟨⟨b, v₁⟩, V⟩, hb_p, X, Y, Z⟩).ttang)).symm
      (trivTDeltaAP ⟨p, ⟨⟨b, v₁⟩, V⟩, hb_p, X, Y, Z⟩).ttang.2
  have hrhs_adj :
      adjointCoadjointPairing (IG := IG) (G := G) (P := P) (mkCoadjointAt p hb_p C)
        (((congrArg TotalSpace.proj hbase).trans
          (congrArg TotalSpace.proj (tauTM_apply IB
            (trivTDeltaAP ⟨p, ⟨⟨b, v₁⟩, V⟩, hb_p, X, Y, Z⟩).ttang))).symm ▸
          (trivTDeltaAP ⟨p, ⟨⟨b, v₁⟩, V⟩, hb_p, X, Y, Z⟩).adj₂) =
      C (⁅Y, X⁆ + Z) := by
    have hgen : ∀ (b₂ : B) (hb₂ : b₂ = b) (e : b₂ = b) (x : AdjointBundle IG G P b₂),
        adjointCoadjointPairing (IG := IG) (G := G) (P := P)
          (mkCoadjointAt p hb_p C) (e ▸ x) =
        adjointCoadjointPairing (IG := IG) (G := G) (P := P)
          (mkCoadjointAt p hb_p C) (hb₂ ▸ x) := by
      rintro b₂ hb₂ e x; cases Subsingleton.elim e hb₂; rfl
    exact (hgen (trivTDeltaAP ⟨p, ⟨⟨b, v₁⟩, V⟩, hb_p, X, Y, Z⟩).ttang.1.1 rfl
      ((congrArg TotalSpace.proj hbase).trans
        (congrArg TotalSpace.proj (tauTM_apply IB
          (trivTDeltaAP ⟨p, ⟨⟨b, v₁⟩, V⟩, hb_p, X, Y, Z⟩).ttang))).symm
      (trivTDeltaAP ⟨p, ⟨⟨b, v₁⟩, V⟩, hb_p, X, Y, Z⟩).adj₂).trans
      (hpair_mkAt p hb_p hb_p C (⁅Y, X⁆ + Z))
  have hmid :
      tangentCotangentPairing IB q₀.ttcot (canonicalFlip IB ⟨⟨b, v₁⟩, V⟩) +
        C (⁅X, Y⁆ + (conn.trivKappaP ⟨p, ⟨⟨b, v₁⟩, V⟩, hb_p, X, Y, Z⟩).alg₃) +
        (-adDual (IG := IG) X C) Y =
      ωv V + C (⁅Y, X⁆ + Z) := by
    dsimp only [r₀] at hpair_base
    simp only [zero_apply, add_zero, neg_apply, adDual_apply, map_add] at hpair_base ⊢
    have hκ_tt : (conn.trivKappaP ⟨p, ⟨⟨b, v₁⟩, V⟩, hb_p, X, Y, Z⟩).ttang =
        canonicalFlip IB ⟨⟨b, v₁⟩, V⟩ := rfl
    rw [hκ_tt] at hpair_base
    have hskew : C ⁅X, Y⁆ = -C ⁅Y, X⁆ := by rw [← lie_skew X Y, map_neg]
    linarith
  exact (hgoal_lhs _ heps_eq hproj_eq).trans
    (hmid.trans (congrArg₂ (· + ·) hrhs_v.symm hrhs_adj.symm))

/-! ### Sections 5.7–5.8: Coisotropic locus `L̃`, `T^* A^*(P)`, and symplectic map `η̃_{A(P)}` -/

/-- Coisotropic submanifold `L̃ ⊆ TrivDoubleCotangent` (`main.tex` L1124): `B = ad^*_Z(A)`. -/
@[expose] def coisotropicSubmanifoldL [FiniteDimensional ℝ EG] :
    Set (TrivDoubleCotangent IB IG G P) :=
  {s | s.coad₂ = adDual (IG := IG) s.alg s.coad₁}

omit [∀ b, TopologicalSpace (P b)] [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)]
  [PrincipalBundle G P] [ContMDiffFiberBundle ∞ G P IB IG] in
/-- Annihilator characterization of `L̃` (`main.tex` L1122–1125): `s ∈ L̃` iff `s` annihilates every
kernel element `(0, Y, ad^*_Y A) ∈ ker T̃δ_{A^*(P)}` under `\eqref{eq:triv_pairing_T*T*P}`. -/
theorem mem_coisotropicSubmanifoldL_iff_annihilates [FiniteDimensional ℝ EG]
    (s : TrivDoubleCotangent IB IG G P) :
    s ∈ coisotropicSubmanifoldL (IB := IB) (IG := IG) (G := G) (P := P) ↔
      ∀ Y : GroupLieAlgebra IG G,
        s.cotcot.2 0 + s.coad₂ Y + (adDual (IG := IG) Y s.coad₁) s.alg = 0 := by
  let : CompleteSpace EG := FiniteDimensional.completeSpace ℝ EG
  let : LieGroup IG (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  change s.coad₂ = adDual (IG := IG) s.alg s.coad₁ ↔ _
  constructor
  · intro hs Y
    rw [hs, map_zero, zero_add, adDual_apply, adDual_apply, ← lie_skew Y s.alg, map_neg]
    ring
  · intro hann
    ext Y
    have hY := hann Y
    rw [map_zero, zero_add, adDual_apply, ← lie_skew Y s.alg, map_neg] at hY
    rw [adDual_apply]
    linarith

/-- Right `G`-action on `L̃` (`main.tex` L1128):
`(p, ψ, A, ad^*_Z A, Z) · g = (p g, ψ, Ad^*_g A, (ad_Z ∘ Ad_g)^* A, Ad_{g⁻¹} Z)`. -/
instance [FiniteDimensional ℝ EG] :
    MulAction Gᵐᵒᵖ (coisotropicSubmanifoldL (IB := IB) (IG := IG) (G := G) (P := P)) where
  smul g s :=
    ⟨{ point := op (unop g) • s.1.point
       cotcot := s.1.cotcot
       base_eq := s.1.base_eq.trans (principalProj_op_smul (unop g) s.1.point).symm
       coad₁ := AdDual (IG := IG) (unop g) s.1.coad₁
       coad₂ := AdDual (IG := IG) (unop g) (adDual (IG := IG) s.1.alg s.1.coad₁)
       alg := Lie.adjointContinuousLinearMap (I := IG) (unop g)⁻¹ s.1.alg }, by
      exact AdDual_adDual (unop g) s.1.alg s.1.coad₁⟩
  one_smul s := by
    rcases s with ⟨⟨p, ψ, hbase, A, B₂, Z⟩, hs⟩
    have hs' : B₂ = adDual (IG := IG) Z A := hs
    subst hs'
    apply Subtype.ext
    refine TrivDoubleCotangent.ext (one_smul Gᵐᵒᵖ p) rfl (AdDual_one A) (AdDual_one _) ?_
    dsimp only [HSMul.hSMul, SMul.smul]
    simp only [unop_one, inv_one, Lie.adjointContinuousLinearMap_one,
      ContinuousLinearMap.id_apply]
  mul_smul g h s := by
    obtain ⟨g, rfl⟩ := MulOpposite.op_surjective g
    obtain ⟨h, rfl⟩ := MulOpposite.op_surjective h
    rcases s with ⟨⟨p, ψ, hbase, A, B₂, Z⟩, hs⟩
    apply Subtype.ext
    refine TrivDoubleCotangent.ext (mul_smul (op g) (op h) p) rfl (AdDual_mul h g A) ?_ ?_
    · dsimp only [HSMul.hSMul, SMul.smul]
      simp only [← op_mul, unop_op]
      rw [AdDual_mul, AdDual_adDual]
    · dsimp only [HSMul.hSMul, SMul.smul]
      simp only [← op_mul, unop_op, mul_inv_rev, Lie.adjointContinuousLinearMap_mul,
        ContinuousLinearMap.comp_apply]

/-- `G`-invariant projection `T̃^*δ_{A^*(P)} : L̃ → T^*(T^*B) ×_B ad^* P ×_B ad P`
(`main.tex` L1132–1133). -/
@[expose] def trivTStarDeltaAStarP [FiniteDimensional ℝ EG]
    (s : coisotropicSubmanifoldL (IB := IB) (IG := IG) (G := G) (P := P)) :
    TrivCotangentDualAtiyah IB IG G P where
  cotcot := s.1.cotcot
  coad := mkCoadjointAt s.1.point s.1.base_eq s.1.coad₁
  adj := mkAdjointAt s.1.point s.1.base_eq s.1.alg

omit [ContMDiffFiberBundle ∞ G P IB IG] in
@[simp]
theorem trivTStarDeltaAStarP_op_smul [FiniteDimensional ℝ EG] (g : G)
    (s : coisotropicSubmanifoldL (IB := IB) (IG := IG) (G := G) (P := P)) :
    trivTStarDeltaAStarP (op g • s) = trivTStarDeltaAStarP s := by
  refine TrivCotangentDualAtiyah.ext rfl ?_ ?_
  · exact mkCoadjointAt_op_smul g s.1.point s.1.base_eq s.1.coad₁
  · exact mkAdjointAt_op_smul g s.1.point s.1.base_eq s.1.alg

/-- Orbit bijection `μ_{T^*A^*(P)} : L̃ / G ≃ T^*(T^*B) ×_B ad^* P ×_B ad P`
(`main.tex` L1137–1140).
-/
def muTStarAStarP [FiniteDimensional ℝ EG] :
    MulAction.orbitRel.Quotient Gᵐᵒᵖ
        (coisotropicSubmanifoldL (IB := IB) (IG := IG) (G := G) (P := P)) ≃
      TrivCotangentDualAtiyah IB IG G P where
  toFun q := Quotient.liftOn' q trivTStarDeltaAStarP fun _ y ⟨g, h⟩ ↦ by
    obtain ⟨g, rfl⟩ := MulOpposite.op_surjective g
    exact h ▸ trivTStarDeltaAStarP_op_smul g y
  invFun u :=
    let p₀ := baseRefPoint (G := G) (P := P) u.cotcot.1.1
    let hb := baseRefPoint_proj (G := G) (P := P) u.cotcot.1.1
    let A := Function.surjInv (mkCoadjointAt_bijective (IG := IG) p₀ hb).2 u.coad
    let Z := Function.surjInv (mkAdjointAt_bijective (IG := IG) p₀ hb).2 u.adj
    Quotient.mk'' ⟨⟨p₀, u.cotcot, hb, A, adDual (IG := IG) Z A, Z⟩, rfl⟩
  left_inv q := Quotient.inductionOn' q fun ⟨s, hs⟩ ↦ by
    dsimp only
    simp only [Quotient.liftOn'_mk'', trivTStarDeltaAStarP]
    let p₀ := baseRefPoint (G := G) (P := P) s.cotcot.1.1
    have hb : s.cotcot.1.1 = principalProj G P p₀ :=
      baseRefPoint_proj (G := G) (P := P) s.cotcot.1.1
    obtain ⟨g, hg⟩ := exists_op_smul_eq_of_proj_eq (p₁ := p₀) (p₂ := s.point)
      (hb.symm.trans s.base_eq)
    let A₀ := Function.surjInv (mkCoadjointAt_bijective (IG := IG) p₀ hb).2
      (mkCoadjointAt s.point s.base_eq s.coad₁)
    let Z₀ := Function.surjInv (mkAdjointAt_bijective (IG := IG) p₀ hb).2
      (mkAdjointAt s.point s.base_eq s.alg)
    have hA₀ := Function.surjInv_eq (mkCoadjointAt_bijective (IG := IG) p₀ hb).2
      (mkCoadjointAt s.point s.base_eq s.coad₁)
    have hZ₀ := Function.surjInv_eq (mkAdjointAt_bijective (IG := IG) p₀ hb).2
      (mkAdjointAt s.point s.base_eq s.alg)
    have hA_eq : AdDual (IG := IG) g A₀ = s.coad₁ := by
      apply (mkCoadjointAt_bijective (IG := IG) s.point s.base_eq).1
      have hgen : ∀ (p₁ p₂ : ManifoldTotalSpace G P) (hp : p₁ = p₂)
          (e₁ : s.cotcot.1.1 = principalProj G P p₁) (e₂ : s.cotcot.1.1 = principalProj G P p₂)
          (D : StrongDual ℝ (GroupLieAlgebra IG G)),
          mkCoadjointAt (IG := IG) p₂ e₂ D = mkCoadjointAt (IG := IG) p₁ e₁ D := by
        rintro p₁ _ rfl e₁ e₂ D; cases Subsingleton.elim e₁ e₂; rfl
      rw [hgen (op g • p₀) s.point hg (hb.trans (principalProj_op_smul g p₀).symm) s.base_eq,
        mkCoadjointAt_op_smul g p₀ hb A₀, hA₀]
    have hZ_eq : Lie.adjointContinuousLinearMap (I := IG) g⁻¹ Z₀ = s.alg := by
      apply (mkAdjointAt_bijective (IG := IG) s.point s.base_eq).1
      have hgen : ∀ (p₁ p₂ : ManifoldTotalSpace G P) (hp : p₁ = p₂)
          (e₁ : s.cotcot.1.1 = principalProj G P p₁) (e₂ : s.cotcot.1.1 = principalProj G P p₂)
          (Y : GroupLieAlgebra IG G),
          mkAdjointAt (IG := IG) p₂ e₂ Y = mkAdjointAt (IG := IG) p₁ e₁ Y := by
        rintro p₁ _ rfl e₁ e₂ Y; cases Subsingleton.elim e₁ e₂; rfl
      rw [hgen (op g • p₀) s.point hg (hb.trans (principalProj_op_smul g p₀).symm) s.base_eq,
        mkAdjointAt_op_smul g p₀ hb Z₀, hZ₀]
    let s₀ : coisotropicSubmanifoldL (IB := IB) (IG := IG) (G := G) (P := P) :=
      ⟨⟨p₀, s.cotcot, hb, A₀, adDual (IG := IG) Z₀ A₀, Z₀⟩, rfl⟩
    have hsmul : op g • s₀ = ⟨s, hs⟩ := by
      apply Subtype.ext
      have hs' : s.coad₂ = adDual (IG := IG) s.alg s.coad₁ := hs
      refine TrivDoubleCotangent.ext hg rfl hA_eq ?_ hZ_eq
      dsimp only [HSMul.hSMul, SMul.smul, unop_op, s₀]
      rw [AdDual_adDual, hZ_eq, hA_eq, ← hs']
    change Quotient.mk'' s₀ = Quotient.mk'' ⟨s, hs⟩
    rw [← hsmul]
    exact (MulAction.orbitRel.Quotient.quotient_smul_eq (g := op g)).symm
  right_inv u := by
    rcases u with ⟨Θ, A_ad, Z_ad⟩
    dsimp only
    simp only [Quotient.liftOn'_mk'', trivTStarDeltaAStarP]
    let p₀ := baseRefPoint (G := G) (P := P) Θ.1.1
    have hb : Θ.1.1 = principalProj G P p₀ := baseRefPoint_proj (G := G) (P := P) Θ.1.1
    exact TrivCotangentDualAtiyah.ext rfl
      (Function.surjInv_eq (mkCoadjointAt_bijective (IG := IG) p₀ hb).2 A_ad)
      (Function.surjInv_eq (mkAdjointAt_bijective (IG := IG) p₀ hb).2 Z_ad)

/-- **Trivialized symplectic map on the Atiyah algebroid (`η̃_{A(P)}`, `main.tex` L1153–1155)**:
`(Θ, 𝒜, 𝒵) ↦ (β_B⁻¹(Θ) ˙- Ω^*_{(b, ξ_{TB}(Θ))}(𝒜), 𝒜, -ad^*_𝒵(𝒜))`. -/
@[expose] def PrincipalConnection.trivEtaAP
    [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (u : TrivCotangentDualAtiyah IB IG G P) : TrivTangentDualAtiyah IB IG G P :=
  let hβ : (tulczyjewBetaInv IB u.cotcot).1.1 = u.cotcot.1.1 :=
    congrArg TotalSpace.proj (tulczyjewBetaInv_proj IB u.cotcot)
  let η : TangentSpace IB (tulczyjewBetaInv IB u.cotcot).1.1 →L[ℝ] ℝ :=
    hβ.symm ▸ conn.dualCurvatureSection ((xiTM_proj IB u.cotcot) ▸ (xiTM IB u.cotcot).2) u.coad
  let ttc := tangentCotangentCoreSub IB (tulczyjewBetaInv IB u.cotcot) η
  let hsub : ttc.1.1 = u.cotcot.1.1 :=
    (congrArg TotalSpace.proj
      (tangentCotangentCoreSub_proj IB (tulczyjewBetaInv IB u.cotcot) η)).trans hβ
  { ttcot := ttc
    coad₁ := hsub.symm ▸ u.coad
    coad₂ := hsub.symm ▸ (-adDualBundle u.adj u.coad) }

/-- **Commutativity of the symplectic reduction square (`main.tex` L1144–1155)**:
`T̃δ_{A^*(P)} ∘ β̃_P⁻¹|_{L̃} = η̃_{A(P)} ∘ T̃^*δ_{A^*(P)}`. -/
theorem PrincipalConnection.trivTDeltaAStarP_trivBetaPInv_eq_trivEtaAP
    [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (s : coisotropicSubmanifoldL (IB := IB) (IG := IG) (G := G) (P := P)) :
    trivTDeltaAStarP (conn.trivBetaPInv s.1) =
      conn.trivEtaAP (trivTStarDeltaAStarP s) := by
  rcases s with ⟨⟨p, ⟨⟨b, φ₀⟩, f_cov⟩, hbase, A, B₂, Z⟩, hs⟩
  have hs' : B₂ = adDual (IG := IG) Z A := hs
  subst hs'
  dsimp only at hbase
  let Θ₀ : CotangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B) := ⟨⟨b, φ₀⟩, f_cov⟩
  let e₁ : (tulczyjewBetaInv IB Θ₀).1.1 = b :=
    congrArg TotalSpace.proj (tulczyjewBetaInv_proj IB Θ₀)
  let e₂ : (tulczyjewBetaInv IB Θ₀).1.1 = principalProj G P p := e₁.trans hbase
  let e₃ : (xiTM IB Θ₀).1 = b := xiTM_proj IB Θ₀
  let e₄ : (xiTM IB Θ₀).1 = principalProj G P p := e₃.trans hbase
  have hcurv : (e₂.symm ▸ conn.curvatureCoreCovec p (e₄ ▸ (xiTM IB Θ₀).2) A) =
      (e₁.symm ▸ conn.dualCurvatureSection (e₃ ▸ (xiTM IB Θ₀).2)
        (mkCoadjointAt p hbase A)) := by
    rw [conn.dualCurvatureSection_mkAt p hbase]
    have hgen : ∀ (b₁ b₂ b₃ : B) (a₁ : b₁ = b₂) (a₂ : b₁ = b₃) (a₃ : b₂ = b₃)
        (f : TangentSpace IB b₃ →L[ℝ] ℝ),
        (a₂.symm ▸ f) = (a₁.symm ▸ (a₃.symm ▸ f)) := by
      rintro b₁ _ _ rfl rfl a₃ f; cases a₃; rfl
    have hu : (e₄ ▸ (xiTM IB Θ₀).2) = (hbase ▸ (e₃ ▸ (xiTM IB Θ₀).2)) := by
      have hgenu : ∀ (b₁ b₂ b₃ : B) (a₁ : b₁ = b₂) (a₂ : b₁ = b₃) (a₃ : b₂ = b₃)
          (w : TangentSpace IB b₁), (a₂ ▸ w) = (a₃ ▸ (a₁ ▸ w)) := by
        rintro b₁ _ _ rfl rfl a₃ w; cases a₃; rfl
      exact hgenu _ _ _ e₃ e₄ hbase _
    rw [hu]
    exact hgen _ _ _ e₁ e₂ hbase _
  have httc :
      (trivTDeltaAStarP (conn.trivBetaPInv ⟨p, Θ₀, hbase, A, adDual (IG := IG) Z A, Z⟩)).ttcot =
      (conn.trivEtaAP (trivTStarDeltaAStarP
        ⟨⟨p, Θ₀, hbase, A, adDual (IG := IG) Z A, Z⟩, hs⟩)).ttcot :=
    congrArg (tangentCotangentCoreSub IB (tulczyjewBetaInv IB Θ₀)) hcurv
  have hcoad_cast : ∀ (ttc₁ ttc₂ : TangentBundle (IB.prod 𝓘(ℝ, EB →L[ℝ] ℝ)) (CotangentBundle IB B))
      (ht : ttc₁ = ttc₂) (a₁ : ttc₁.1.1 = principalProj G P p) (a₂ : ttc₂.1.1 = b)
      (D : StrongDual ℝ (GroupLieAlgebra IG G)),
      HEq (mkCoadjointAt (IG := IG) p a₁ D) (a₂.symm ▸ mkCoadjointAt (IG := IG) p hbase D) := by
    rintro ttc₁ _ rfl a₁ a₂ D
    have hgen : ∀ (b₁ : B) (c₂ : b₁ = b) (c₁ : b₁ = principalProj G P p),
        mkCoadjointAt (IG := IG) p c₁ D = c₂.symm ▸ mkCoadjointAt (IG := IG) p hbase D := by
      rintro _ rfl c₁; cases Subsingleton.elim c₁ hbase; rfl
    exact heq_of_eq (hgen _ a₂ a₁)
  let hsub₁ : (trivTDeltaAStarP
      (conn.trivBetaPInv ⟨p, Θ₀, hbase, A, adDual (IG := IG) Z A, Z⟩)).ttcot.1.1 =
      principalProj G P p :=
    (congrArg TotalSpace.proj (tangentCotangentCoreSub_proj IB (tulczyjewBetaInv IB Θ₀) _)).trans
      e₂
  let hsub₂ : (conn.trivEtaAP (trivTStarDeltaAStarP
      ⟨⟨p, Θ₀, hbase, A, adDual (IG := IG) Z A, Z⟩, hs⟩)).ttcot.1.1 = b :=
    (congrArg TotalSpace.proj (tangentCotangentCoreSub_proj IB (tulczyjewBetaInv IB Θ₀) _)).trans
      e₁
  refine TrivTangentDualAtiyah.ext httc
    (coad_eq_of_heq (IG := IG) (G := G) (P := P) (congrArg (fun x ↦ x.1.1) httc)
      (hcoad_cast _ _ httc hsub₁ hsub₂ A)) ?_
  have hc₂ : mkCoadjointAt p hsub₁
      (-adDual (IG := IG) Z A + adDual (IG := IG) Z A - adDual (IG := IG) Z A) =
      mkCoadjointAt p hsub₁ (-adDual (IG := IG) Z A) := by
    rw [neg_add_cancel, zero_sub]
  have hd₂ : hsub₂.symm ▸ (-adDualBundle (mkAdjointAt p hbase Z) (mkCoadjointAt p hbase A)) =
      hsub₂.symm ▸ mkCoadjointAt p hbase (-adDual (IG := IG) Z A) := by
    rw [adDualBundle_mkAt, ← mkCoadjointAt_neg]
  exact coad_eq_of_heq (congrArg (fun x ↦ x.1.1) httc)
    ((heq_of_eq hc₂).trans
      ((hcoad_cast _ _ httc hsub₁ hsub₂ (-adDual (IG := IG) Z A)).trans (heq_of_eq hd₂.symm)))

/-! ### Section 5.9: Reduced Tulczyjew triple diagram and dynamics on `A(P)` -/

/-- **Commutativity of the reduced Tulczyjew triple diagram (`\eqref{xy:triple_on_A(P)}`,
`main.tex` L1162–1171)**. -/
theorem PrincipalConnection.trivAtiyahTriple_comm
    [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG]
    (conn : PrincipalConnection IB IG G P)
    (u_C : TrivCotangentAtiyah IB IG G P)
    (u_S : TrivCotangentDualAtiyah IB IG G P) :
    (⟨tauTStarM IB (conn.trivEpsilonAP u_C).ttcot,
        (congrArg TotalSpace.proj (tauTStarM_apply IB (conn.trivEpsilonAP u_C).ttcot)).symm ▸
          (conn.trivEpsilonAP u_C).coad₁⟩ :
      TrivDualAtiyah IB IG G P) =
      ⟨xiTStarM IB u_C.cotang, (xiTStarM_proj IB u_C.cotang).symm ▸ u_C.coad⟩ ∧
    tangentPiM IB (conn.trivEpsilonAP u_C).ttcot =
      trivAtiyahAnchor
        (⟨piTM IB u_C.cotang,
          (congrArg TotalSpace.proj (piTM_apply IB u_C.cotang)).symm ▸ u_C.adj⟩ :
          TrivAtiyah IB IG G P) ∧
    (⟨tauTStarM IB (conn.trivEtaAP u_S).ttcot,
        (congrArg TotalSpace.proj (tauTStarM_apply IB (conn.trivEtaAP u_S).ttcot)).symm ▸
          (conn.trivEtaAP u_S).coad₁⟩ :
      TrivDualAtiyah IB IG G P) =
      ⟨piTStarM IB u_S.cotcot,
        (congrArg TotalSpace.proj (piTStarM_apply IB u_S.cotcot)).symm ▸ u_S.coad⟩ ∧
    tangentPiM IB (conn.trivEtaAP u_S).ttcot = xiTM IB u_S.cotcot := by
  have h3 : tauTStarM IB (conn.trivEtaAP u_S).ttcot = piTStarM IB u_S.cotcot :=
    (tauTStarM_tangentCotangentCoreSub IB (tulczyjewBetaInv IB u_S.cotcot) _).trans
      (tauTStarM_tulczyjewBetaInv IB u_S.cotcot)
  refine ⟨(conn.trivEpsilonAP_dvb_comm u_C).1, (conn.trivEpsilonAP_dvb_comm u_C).2,
    TrivDualAtiyah.ext h3 ?_, ?_⟩
  · have hgen : ∀ (b₁ b₂ b₃ : B) (e₁ : b₁ = b₂) (e₂ : b₁ = b₃) (e₃ : b₃ = b₂)
        (x : CoadjointBundle IG G P b₂),
        HEq (e₂ ▸ (e₁.symm ▸ x)) (e₃.symm ▸ x) := by
      rintro b₁ _ _ rfl rfl e₃ x; cases e₃; rfl
    exact coad_eq_of_heq (congrArg TotalSpace.proj h3)
      (hgen (conn.trivEtaAP u_S).ttcot.1.1 u_S.cotcot.1.1
        (tauTStarM IB (conn.trivEtaAP u_S).ttcot).1
        ((congrArg TotalSpace.proj
          (tangentCotangentCoreSub_proj IB (tulczyjewBetaInv IB u_S.cotcot) _)).trans
          (congrArg TotalSpace.proj (tulczyjewBetaInv_proj IB u_S.cotcot)))
        (congrArg TotalSpace.proj (tauTStarM_apply IB (conn.trivEtaAP u_S).ttcot)).symm
        (congrArg TotalSpace.proj h3).symm u_S.coad)
  · exact (tangentPiM_tangentCotangentCoreSub IB (tulczyjewBetaInv IB u_S.cotcot) _).trans
      (tangentPiM_tulczyjewBetaInv IB u_S.cotcot)

/-- Reduced Lagrangian `l̃ : TB ⊕_B ad P → ℝ` induced by a `G`-invariant Lagrangian `L` on `TP`
(`main.tex` L1173). -/
def PrincipalConnection.reducedLagrangian (conn : PrincipalConnection IB IG G P)
    (L : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → ℝ)
    (a : TrivAtiyah IB IG G P) : ℝ :=
  let p₀ := baseRefPoint (G := G) (P := P) a.tang.1
  let hb := baseRefPoint_proj (G := G) (P := P) a.tang.1
  let X := Function.surjInv (mkAdjointAt_bijective (IG := IG) p₀ hb).2 a.adj
  L (conn.trivTP.symm ⟨p₀, hb ▸ a.tang.2, X⟩)

theorem PrincipalConnection.reducedLagrangian_quo (conn : PrincipalConnection IB IG G P)
    (L : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → ℝ)
    (hinv : ∀ (g : G) (V : TrivTangent IB IG G P),
      L (conn.trivTP.symm (op g • V)) = L (conn.trivTP.symm V))
    (V : TrivTangent IB IG G P) :
    conn.reducedLagrangian L (quo V) = L (conn.trivTP.symm V) := by
  dsimp only [reducedLagrangian]
  let b := principalProj G P V.point
  let p₀ := baseRefPoint (G := G) (P := P) b
  have hb : b = principalProj G P p₀ := baseRefPoint_proj (G := G) (P := P) b
  obtain ⟨g, hg⟩ := exists_op_smul_eq_of_proj_eq (p₁ := p₀) (p₂ := V.point) hb.symm
  let X₀ := Function.surjInv (mkAdjointAt_bijective (IG := IG) p₀ hb).2
    (mkAdjointAt V.point rfl V.alg)
  have hX₀ := Function.surjInv_eq (mkAdjointAt_bijective (IG := IG) p₀ hb).2
    (mkAdjointAt V.point rfl V.alg)
  have hX_eq : Lie.adjointContinuousLinearMap (I := IG) g⁻¹ X₀ = V.alg := by
    apply (mkAdjointAt_bijective (IG := IG) V.point rfl).1
    have hgen : ∀ (p₁ p₂ : ManifoldTotalSpace G P) (hp : p₁ = p₂)
        (e₁ : b = principalProj G P p₁) (e₂ : b = principalProj G P p₂)
        (Y : GroupLieAlgebra IG G),
        mkAdjointAt (IG := IG) p₂ e₂ Y = mkAdjointAt (IG := IG) p₁ e₁ Y := by
      rintro p₁ _ rfl e₁ e₂ Y; cases Subsingleton.elim e₁ e₂; rfl
    rw [hgen (op g • p₀) V.point hg (hb.trans (principalProj_op_smul g p₀).symm) rfl,
      mkAdjointAt_op_smul g p₀ hb X₀, hX₀]
  have hsmul : op g • (⟨p₀, hb ▸ V.vec, X₀⟩ : TrivTangent IB IG G P) = V := by
    have hcast_id : ∀ (b₁ b₂ : B) (e : b₁ = b₂) (w : TangentSpace IB b₁),
        tangentSpaceCastModel IB b₂ (e ▸ w) = tangentSpaceCastModel IB b₁ w := by
      rintro b₁ _ rfl w; rfl
    refine TrivTangent.ext hg ?_ hX_eq
    dsimp only [HSMul.hSMul, SMul.smul]
    exact (hcast_id _ _ (principalProj_op_smul g p₀).symm (hb ▸ V.vec)).trans
      (hcast_id _ _ hb V.vec)
  exact (hinv g ⟨p₀, hb ▸ V.vec, X₀⟩).symm.trans (by rw [hsmul])

/-- **Reduced Lagrangian dynamics on `A(P)` (`main.tex` L1175–1180)**:
when `dL` lies in the coisotropic submanifold `K̃` (`∂_G L̃_V = -ad^*_X(∂_𝔤 L̃_V)` for all `V`),
reducing `i_{TT^*P}(𝒟)` via `T̃δ_{A^*(P)}` yields `ε̃_{A(P)} ∘ dl̃`, with the exact formula of
`main.tex` L1176–1180. -/
theorem PrincipalConnection.mem_reducedLagrangianDynamics_iff
    [CompleteSpace EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
    (conn : PrincipalConnection IB IG G P)
    (L : TangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → ℝ)
    (hK : ∀ V : TrivTangent IB IG G P,
      conn.partialGL L V = -adDual (IG := IG) V.alg (conn.partialAlgL L V))
    (d : TrivTangentDualAtiyah IB IG G P) :
    d ∈ trivTDeltaAStarP '' (conn.trivTTStarP '' lagrangianDynamics (IB.prod IG) L) ↔
      ∃ V : TrivTangent IB IG G P,
        let hb := conn.partialTML_base_eq L V
        let hu : (piTM IB (conn.partialTML L V)).1 = principalProj G P V.point :=
          (congrArg TotalSpace.proj (piTM_apply IB (conn.partialTML L V))).trans hb
        let hα : (tulczyjewAlphaInv IB (conn.partialTML L V)).1.1 = principalProj G P V.point :=
          ((congrArg TotalSpace.proj (tulczyjewAlphaInv_proj IB (conn.partialTML L V))).trans
            (xiTStarM_proj IB (conn.partialTML L V))).trans hb
        let η := hα.symm ▸ conn.curvatureCoreCovec V.point
          (hu ▸ (piTM IB (conn.partialTML L V)).2) (conn.partialAlgL L V)
        let ttc := tangentCotangentCoreSub IB (tulczyjewAlphaInv IB (conn.partialTML L V)) η
        let hsub : ttc.1.1 = principalProj G P V.point :=
          (congrArg TotalSpace.proj
            (tangentCotangentCoreSub_proj IB (tulczyjewAlphaInv IB (conn.partialTML L V)) η)).trans
            hα
        d = conn.trivEpsilonAP
          { cotang := conn.partialTML L V
            adj := mkAdjointAt V.point hb V.alg
            coad := mkCoadjointAt V.point hb (conn.partialAlgL L V) } ∧
        d =
          { ttcot := ttc
            coad₁ := mkCoadjointAt V.point hsub (conn.partialAlgL L V)
            coad₂ := mkCoadjointAt V.point hsub
              (-adDual (IG := IG) V.alg (conn.partialAlgL L V)) } := by
  constructor
  · rintro ⟨q, hq_mem, rfl⟩
    obtain ⟨V, rfl⟩ := (conn.mem_trivLagrangianDynamics_iff L q).1 hq_mem
    have hb := conn.partialTML_base_eq L V
    refine ⟨V, ?_, ?_⟩
    · have hr : ({ point := V.point
                   cotang := conn.partialTML L V
                   base_eq := hb
                   alg := V.alg
                   coad₁ := conn.partialGL L V
                   coad₂ := conn.partialAlgL L V } : TrivCotangentTangent IB IG G P) ∈
          coisotropicSubmanifoldK (IB := IB) (IG := IG) (G := G) (P := P) := hK V
      exact conn.trivTDeltaAStarP_trivAlphaPInv_eq_trivEpsilonAP ⟨_, hr⟩
    · refine TrivTangentDualAtiyah.ext rfl rfl ?_
      refine congrArg (mkCoadjointAt V.point _) ?_
      change (conn.partialGL L V + adDual (IG := IG) V.alg (conn.partialAlgL L V)) -
          adDual (IG := IG) V.alg (conn.partialAlgL L V) =
        -adDual (IG := IG) V.alg (conn.partialAlgL L V)
      rw [hK V, neg_add_cancel, zero_sub]
  · rintro ⟨V, hd_eps, _⟩
    have hb := conn.partialTML_base_eq L V
    have hr : ({ point := V.point
                 cotang := conn.partialTML L V
                 base_eq := hb
                 alg := V.alg
                 coad₁ := conn.partialGL L V
                 coad₂ := conn.partialAlgL L V } : TrivCotangentTangent IB IG G P) ∈
        coisotropicSubmanifoldK (IB := IB) (IG := IG) (G := G) (P := P) := hK V
    refine ⟨conn.trivAlphaPInv ⟨V.point, conn.partialTML L V, hb, V.alg,
      conn.partialGL L V, conn.partialAlgL L V⟩, ?_, ?_⟩
    · exact (conn.mem_trivLagrangianDynamics_iff L _).2 ⟨V, rfl⟩
    · rw [hd_eps]
      exact conn.trivTDeltaAStarP_trivAlphaPInv_eq_trivEpsilonAP ⟨_, hr⟩

/-- Reduced Hamiltonian `h̃ : T^*B ⊕_B ad^* P → ℝ` induced by a coadjoint-invariant Hamiltonian
`H` on `T^*P` (`main.tex` L1183). -/
def PrincipalConnection.reducedHamiltonian
    (conn : PrincipalConnection IB IG G P)
    (H : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → ℝ)
    (a : TrivDualAtiyah IB IG G P) : ℝ :=
  let p₀ := baseRefPoint (G := G) (P := P) a.cot.1
  let hb := baseRefPoint_proj (G := G) (P := P) a.cot.1
  let A := Function.surjInv (mkCoadjointAt_bijective (IG := IG) p₀ hb).2 a.coad
  H (conn.trivTStarP.symm ⟨p₀, hb ▸ a.cot.2, A⟩)

/-- **Reduced Hamiltonian dynamics on `A(P)` (`main.tex` L1185–1193)**:
when `dH` lies in the coisotropic submanifold `L̃` (`∂_G H̃_𝔄 = ad^*_{∂_{𝔤^*} H̃_𝔄}(A)` for all
`𝔄`), reducing `i_{TT^*P}(𝒟_H)` via `T̃δ_{A^*(P)}` yields `η̃_{A(P)} ∘ dh̃`, matching
`main.tex` L1189–1193. -/
theorem PrincipalConnection.mem_reducedHamiltonianDynamics_iff
    [FiniteDimensional ℝ EB] [FiniteDimensional ℝ EG] [IB.Boundaryless] [IG.Boundaryless]
    (conn : PrincipalConnection IB IG G P)
    (H : CotangentBundle (IB.prod IG) (ManifoldTotalSpace G P) → ℝ)
    (hL : ∀ 𝔄 : TrivCotangent IB IG G P,
      conn.partialGH H 𝔄 = adDual (IG := IG) (conn.partialCoadH H 𝔄) 𝔄.coad)
    (d : TrivTangentDualAtiyah IB IG G P) :
    d ∈ trivTDeltaAStarP '' (conn.trivTTStarP '' hamiltonianDynamics (IB.prod IG) H) ↔
      ∃ 𝔄 : TrivCotangent IB IG G P,
        let hb := conn.partialTStarMH_base_eq H 𝔄
        let hu : (xiTM IB (conn.partialTStarMH H 𝔄)).1 = principalProj G P 𝔄.point :=
          (xiTM_proj IB (conn.partialTStarMH H 𝔄)).trans hb
        let hβ : (tulczyjewBetaInv IB (conn.partialTStarMH H 𝔄)).1.1 = principalProj G P 𝔄.point :=
          (congrArg TotalSpace.proj (tulczyjewBetaInv_proj IB (conn.partialTStarMH H 𝔄))).trans hb
        let η := hβ.symm ▸ conn.curvatureCoreCovec 𝔄.point
          (hu ▸ (xiTM IB (conn.partialTStarMH H 𝔄)).2) 𝔄.coad
        let ttc := tangentCotangentCoreSub IB (tulczyjewBetaInv IB (conn.partialTStarMH H 𝔄)) η
        let hsub : ttc.1.1 = principalProj G P 𝔄.point :=
          (congrArg TotalSpace.proj
            (tangentCotangentCoreSub_proj IB
              (tulczyjewBetaInv IB (conn.partialTStarMH H 𝔄)) η)).trans hβ
        d = conn.trivEtaAP
          { cotcot := conn.partialTStarMH H 𝔄
            coad := mkCoadjointAt 𝔄.point hb 𝔄.coad
            adj := mkAdjointAt 𝔄.point hb (conn.partialCoadH H 𝔄) } ∧
        d =
          { ttcot := ttc
            coad₁ := mkCoadjointAt 𝔄.point hsub 𝔄.coad
            coad₂ := mkCoadjointAt 𝔄.point hsub
              (-adDual (IG := IG) (conn.partialCoadH H 𝔄) 𝔄.coad) } := by
  constructor
  · rintro ⟨q, hq_mem, rfl⟩
    obtain ⟨𝔄, rfl⟩ := (conn.mem_trivHamiltonianDynamics_iff H q).1 hq_mem
    have hb := conn.partialTStarMH_base_eq H 𝔄
    refine ⟨𝔄, ?_, ?_⟩
    · have hs : ({ point := 𝔄.point
                   cotcot := conn.partialTStarMH H 𝔄
                   base_eq := hb
                   coad₁ := 𝔄.coad
                   coad₂ := conn.partialGH H 𝔄
                   alg := conn.partialCoadH H 𝔄 } : TrivDoubleCotangent IB IG G P) ∈
          coisotropicSubmanifoldL (IB := IB) (IG := IG) (G := G) (P := P) := hL 𝔄
      exact conn.trivTDeltaAStarP_trivBetaPInv_eq_trivEtaAP ⟨_, hs⟩
    · refine TrivTangentDualAtiyah.ext rfl rfl ?_
      refine congrArg (mkCoadjointAt 𝔄.point _) ?_
      change (-conn.partialGH H 𝔄 + adDual (IG := IG) (conn.partialCoadH H 𝔄) 𝔄.coad) -
          adDual (IG := IG) (conn.partialCoadH H 𝔄) 𝔄.coad =
        -adDual (IG := IG) (conn.partialCoadH H 𝔄) 𝔄.coad
      rw [hL 𝔄, neg_add_cancel, zero_sub]
  · rintro ⟨𝔄, hd_eta, _⟩
    have hb := conn.partialTStarMH_base_eq H 𝔄
    have hs : ({ point := 𝔄.point
                 cotcot := conn.partialTStarMH H 𝔄
                 base_eq := hb
                 coad₁ := 𝔄.coad
                 coad₂ := conn.partialGH H 𝔄
                 alg := conn.partialCoadH H 𝔄 } : TrivDoubleCotangent IB IG G P) ∈
        coisotropicSubmanifoldL (IB := IB) (IG := IG) (G := G) (P := P) := hL 𝔄
    refine ⟨conn.trivBetaPInv ⟨𝔄.point, conn.partialTStarMH H 𝔄, hb, 𝔄.coad,
      conn.partialGH H 𝔄, conn.partialCoadH H 𝔄⟩, ?_, ?_⟩
    · exact (conn.mem_trivHamiltonianDynamics_iff H _).2 ⟨𝔄, rfl⟩
    · rw [hd_eta]
      exact conn.trivTDeltaAStarP_trivBetaPInv_eq_trivEtaAP ⟨_, hs⟩

end Common

end Papers.arxiv_2401_01700

end
