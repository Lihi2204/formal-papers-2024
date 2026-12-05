module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Papers.arxiv_2412_10963.ConeContextuality
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.Tactic.Linarith
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Suspension Construction and Pullback Diagram in $\mathbf{Conv}$

Formalizes Definition 5.1, Proposition 5.2,
and Remark 5.3 from Section 5.1 of `arXiv:2412.10963v1`:

1. **Suspension of a simplicial set**: defines $\Sigma X$ (`suspSSet X`) as
   the pushout of $i_1, i_2 \colon X \hookrightarrow CX$ in `SSet.{0}`, proves that $s_1, s_2$ are
   monomorphisms covering $\Sigma X$ (`susp_range_sup_eq_top`), and proves connectedness
   (`isConnectedSSet_suspSSet`) and finite generation (`isFinitelyGeneratedSSet_suspSSet`,
   `finite_suspSSet`).
2. **Pullback square and cube diagram**:
   constructs the commutative cube in $\mathbf{Conv}$ relating
   $D(\mathbf{sSet}(\Sigma X, \Delta_{\mathbb{Z}_m}))$,
   $\mathrm{sDist}(\Sigma X, \Delta_{\mathbb{Z}_m})$, and the $m$-fold joins over $X$, proves that
   the front square is a pullback in $\mathbf{Conv}$ (`suspSDist_isPullback`), and provides the
   unique decomposition constructors `suspMk` and `suspMkComb`.

## Main declarations

- `Papers.arxiv_2412_10963.suspSSet`, `Papers.arxiv_2412_10963.suspInl`,
  `Papers.arxiv_2412_10963.suspInr`, `Papers.arxiv_2412_10963.suspDesc`,
  `Papers.arxiv_2412_10963.susp_range_sup_eq_top`,
  `Papers.arxiv_2412_10963.isConnectedSSet_suspSSet`,
  `Papers.arxiv_2412_10963.isFinitelyGeneratedSSet_suspSSet`: suspension pushout and properties.
- `Papers.arxiv_2412_10963.convexJoinIdDesc`,
  `Papers.arxiv_2412_10963.convexJoinHomIdDesc`,
  `Papers.arxiv_2412_10963.suspConeInlProj`,
  `Papers.arxiv_2412_10963.suspConeInrProj`,
  `Papers.arxiv_2412_10963.suspSDist_isPullback`: commutative cube in $\mathbf{Conv}$ and
  front-square pullback (`pro:suspencontex`).
- `Papers.arxiv_2412_10963.suspMk`, `Papers.arxiv_2412_10963.susp_eq_suspMk`,
  `Papers.arxiv_2412_10963.suspMkComb`: unique suspension distribution decomposition
  (`rem:distinsuspen`).

## Source correspondence

- Section 1 and Section 5.1 of
  `main.tex` (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10963

open CategoryTheory CategoryTheory.Limits Simplicial Opposite Convexity

/-! ### 1. Suspension Construction and Basic Simplicial Properties -/

/-- The suspension $\Sigma X$ of a simplicial set $X$, defined as the pushout of the two copies
of the cone inclusion $i \colon X \hookrightarrow CX$. -/
@[expose] noncomputable def suspSSet (X : SSet.{0}) : SSet.{0} :=
  pushout (coneIncl X) (coneIncl X)

/-- The first ("up") cone inclusion $s_1 \colon CX \hookrightarrow \Sigma X$ into the
suspension. -/
@[expose] noncomputable def suspInl (X : SSet.{0}) : coneSSet X ⟶ suspSSet X :=
  pushout.inl (coneIncl X) (coneIncl X)

/-- The second ("down") cone inclusion $s_2 \colon CX \hookrightarrow \Sigma X$ into the
suspension. -/
@[expose] noncomputable def suspInr (X : SSet.{0}) : coneSSet X ⟶ suspSSet X :=
  pushout.inr (coneIncl X) (coneIncl X)

/-- Pushout commutativity $i \gg s_1 = i \gg s_2$ on $\Sigma X$. -/
theorem susp_condition (X : SSet.{0}) : coneIncl X ≫ suspInl X = coneIncl X ≫ suspInr X :=
  pushout.condition

/-- Categorical pushout witness for the defining square of $\Sigma X$. -/
theorem suspIsPushout (X : SSet.{0}) :
    IsPushout (coneIncl X) (coneIncl X) (suspInl X) (suspInr X) :=
  IsPushout.of_hasPushout (coneIncl X) (coneIncl X)

/-- Universal morphism $\Sigma X \to Y$ induced by two morphisms $f_1, f_2 \colon CX \to Y$
agreeing on $X$. -/
noncomputable def suspDesc {X Y : SSet.{0}} (f₁ f₂ : coneSSet X ⟶ Y)
    (h : coneIncl X ≫ f₁ = coneIncl X ≫ f₂) : suspSSet X ⟶ Y :=
  pushout.desc f₁ f₂ h

@[reassoc (attr := simp)]
theorem suspInl_comp_suspDesc {X Y : SSet.{0}} (f₁ f₂ : coneSSet X ⟶ Y)
    (h : coneIncl X ≫ f₁ = coneIncl X ≫ f₂) :
    suspInl X ≫ suspDesc f₁ f₂ h = f₁ :=
  pushout.inl_desc f₁ f₂ h

@[reassoc (attr := simp)]
theorem suspInr_comp_suspDesc {X Y : SSet.{0}} (f₁ f₂ : coneSSet X ⟶ Y)
    (h : coneIncl X ≫ f₁ = coneIncl X ≫ f₂) :
    suspInr X ≫ suspDesc f₁ f₂ h = f₂ :=
  pushout.inr_desc f₁ f₂ h

/-- Uniqueness of morphisms out of $\Sigma X$ determined on its two cones. -/
theorem susp_hom_ext {X Y : SSet.{0}} {f g : suspSSet X ⟶ Y}
    (hl : suspInl X ≫ f = suspInl X ≫ g) (hr : suspInr X ≫ f = suspInr X ≫ g) : f = g :=
  pushout.hom_ext hl hr

private lemma susp_eval_isPushout (X : SSet.{0}) (m : SimplexCategoryᵒᵖ) :
    IsPushout ((coneIncl X).app m) ((coneIncl X).app m)
      ((suspInl X).app m) ((suspInr X).app m) :=
  ((evaluation SimplexCategoryᵒᵖ (Type 0)).obj m).map_isPushout (suspIsPushout X)

/-- The first cone inclusion $s_1 \colon CX \hookrightarrow \Sigma X$ is a monomorphism. -/
instance instMonoSuspInl (X : SSet.{0}) : Mono (suspInl X) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  have hmono : Mono ((coneIncl X).app m) := inferInstance
  exact Types.pushoutCocone_inr_mono_of_isColimit
    (PushoutCocone.flipIsColimit (susp_eval_isPushout X m).isColimit)

/-- The second cone inclusion $s_2 \colon CX \hookrightarrow \Sigma X$ is a monomorphism. -/
instance instMonoSuspInr (X : SSet.{0}) : Mono (suspInr X) := by
  rw [NatTrans.mono_iff_mono_app]
  intro m
  have hmono : Mono ((coneIncl X).app m) := inferInstance
  exact Types.pushoutCocone_inr_mono_of_isColimit (susp_eval_isPushout X m).isColimit

/-- Every $n$-simplex of $\Sigma X$ lies in the image of $s_1$ or $s_2$. -/
theorem susp_simplex_eq_inl_or_inr (X : SSet.{0}) {n : ℕ} (s : (suspSSet X) _⦋n⦌) :
    (∃ y : (coneSSet X) _⦋n⦌, (suspInl X).app (op ⦋n⦌) y = s) ∨
      (∃ y : (coneSSet X) _⦋n⦌, (suspInr X).app (op ⦋n⦌) y = s) :=
  Types.eq_or_eq_of_isPushout (susp_eval_isPushout X (op ⦋n⦌)) s

/-- The ranges of $s_1$ and $s_2$ cover $\Sigma X$. -/
theorem susp_range_sup_eq_top (X : SSet.{0}) :
    SSet.Subcomplex.range (suspInl X) ⊔ SSet.Subcomplex.range (suspInr X) = ⊤ := by
  ext m s
  simp only [Subfunctor.max_obj, Subfunctor.range_obj, Subfunctor.top_obj, Set.mem_union,
    Set.mem_range, Set.mem_univ, iff_true]
  exact Types.eq_or_eq_of_isPushout (susp_eval_isPushout X m) s

/-- When $X$ is connected, its suspension $\Sigma X$ is connected. -/
theorem isConnectedSSet_suspSSet {X : SSet.{0}} (hX : IsConnectedSSet X) :
    IsConnectedSSet (suspSSet X) := by
  obtain ⟨x₀⟩ := ((isConnectedSSet_iff X).1 hX).1
  let b₀ : (coneSSet X) _⦋0⦌ := (coneIncl X).app (op ⦋0⦌) x₀
  let u₀ : (suspSSet X) _⦋0⦌ := (suspInl X).app (op ⦋0⦌) b₀
  have hu₀_r : (suspInr X).app (op ⦋0⦌) b₀ = u₀ :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (susp_condition X) (op ⦋0⦌)) x₀).symm
  have _ : (coneSSet X).IsConnected :=
    (isConnectedSSet_iff_isConnected (coneSSet X)).1 (isConnectedSSet_coneSSet X)
  have hpi : ∀ v : (suspSSet X) _⦋0⦌, SSet.π₀.mk v = SSet.π₀.mk u₀ := fun v ↦ by
    rcases susp_simplex_eq_inl_or_inr X v with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · have hc := congrArg (SSet.mapπ₀ (suspInl X))
        (Subsingleton.elim (SSet.π₀.mk y) (SSet.π₀.mk b₀))
      simpa only [SSet.mapπ₀_mk] using hc
    · have hc := congrArg (SSet.mapπ₀ (suspInr X))
        (Subsingleton.elim (SSet.π₀.mk y) (SSet.π₀.mk b₀))
      simp only [SSet.mapπ₀_mk] at hc
      exact hc.trans (congrArg SSet.π₀.mk hu₀_r)
  rw [isConnectedSSet_iff_isConnected, SSet.isConnected_iff]
  refine ⟨⟨fun a b ↦ ?_⟩, SSet.Nonempty.mk u₀⟩
  induction a using SSet.π₀.rec with | mk u =>
  induction b using SSet.π₀.rec with | mk v => exact (hpi u).trans (hpi v).symm

/-- When $X$ is finitely generated, its suspension $\Sigma X$ is finitely generated. -/
theorem isFinitelyGeneratedSSet_suspSSet {X : SSet.{0}} (hX : IsFinitelyGeneratedSSet X) :
    IsFinitelyGeneratedSSet (suspSSet X) := by
  classical
  have hC := (isFinitelyGeneratedSSet_iff (coneSSet X)).1 (isFinitelyGeneratedSSet_coneSSet hX)
  rcases hC with ⟨G, hG⟩
  rw [isFinitelyGeneratedSSet_iff]
  refine ⟨(G.image fun g ↦ (⟨g.1, (suspInl X).app (op ⦋g.1⦌) g.2⟩ :
        Σ d : ℕ, (suspSSet X) _⦋d⦌)) ∪
      (G.image fun g ↦ (⟨g.1, (suspInr X).app (op ⦋g.1⦌) g.2⟩ :
        Σ d : ℕ, (suspSSet X) _⦋d⦌)), fun n s ↦ ?_⟩
  rcases susp_simplex_eq_inl_or_inr X s with ⟨y, rfl⟩ | ⟨y, rfl⟩
  · rcases hG n y with ⟨g, hg, θ, rfl⟩
    refine ⟨⟨g.1, (suspInl X).app (op ⦋g.1⦌) g.2⟩,
      Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg), θ, ?_⟩
    exact (NatTrans.naturality_apply (suspInl X) θ.op g.2).symm
  · rcases hG n y with ⟨g, hg, θ, rfl⟩
    refine ⟨⟨g.1, (suspInr X).app (op ⦋g.1⦌) g.2⟩,
      Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg), θ, ?_⟩
    exact (NatTrans.naturality_apply (suspInr X) θ.op g.2).symm

/-- When $X$ is finite, its suspension $\Sigma X$ is finite. -/
theorem finite_suspSSet {X : SSet.{0}} (hX : X.Finite) : (suspSSet X).Finite :=
  (isFinitelyGeneratedSSet_iff_finite _).1
    (isFinitelyGeneratedSSet_suspSSet ((isFinitelyGeneratedSSet_iff_finite _).2 hX))

/-! ### 2. Pullback Square and Cube Diagram in $\mathbf{Conv}$ -/

/-- Extensionality for simplicial distributions on $\Sigma X$: two distributions are equal iff
their pullbacks along $s_1$ and $s_2$ agree. -/
theorem sDist_susp_ext {X Y : SSet.{0}} {p q : sDist (suspSSet X) Y}
    (hl : pullbackMeas (suspInl X) Y p = pullbackMeas (suspInl X) Y q)
    (hr : pullbackMeas (suspInr X) Y p = pullbackMeas (suspInr X) Y q) : p = q := by
  rw [pullbackMeas_apply, pullbackMeas_apply] at hl hr
  exact susp_hom_ext hl hr

/-- Fold map $\mathrm{Id} \star \dots \star \mathrm{Id} \colon \bigstar_{j \in \mathbb{Z}_m}
\mathrm{sDist}(X, \Delta_{\mathbb{Z}_m}) \to \mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$
corresponding to base restriction $i^* \colon \mathrm{sDist}(CX, \Delta_{\mathbb{Z}_m}) \to
\mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$. -/
noncomputable def convexJoinIdDesc (X : SSet.{0}) (m : ℕ) [NeZero m] :
    ConvexSpace.AffineMap ℝ (ConvexJoin fun _ : ZMod m ↦ sDist X (deltaZMod m))
      (sDist X (deltaZMod m)) :=
  ConvexJoin.desc fun _ ↦ ConvexSpace.AffineMap.id (R := ℝ) (sDist X (deltaZMod m))

/-- Fold map $\mathrm{Id} \star \dots \star \mathrm{Id} \colon \bigstar_{j \in \mathbb{Z}_m}
D(\mathbf{sSet}(X, \Delta_{\mathbb{Z}_m})) \to D(\mathbf{sSet}(X, \Delta_{\mathbb{Z}_m}))$
corresponding to $D(i^*)$. -/
noncomputable def convexJoinHomIdDesc (X : SSet.{0}) (m : ℕ) [NeZero m] :
    ConvexSpace.AffineMap ℝ (ConvexJoin fun _ : ZMod m ↦ StdSimplex ℝ (X ⟶ deltaZMod m))
      (StdSimplex ℝ (X ⟶ deltaZMod m)) :=
  ConvexJoin.desc fun _ ↦ ConvexSpace.AffineMap.id (R := ℝ) (StdSimplex ℝ (X ⟶ deltaZMod m))

theorem convexJoinIdDesc_def (X : SSet.{0}) (m : ℕ) [NeZero m] :
    convexJoinIdDesc X m =
      ConvexJoin.desc fun _ ↦ ConvexSpace.AffineMap.id (R := ℝ) (sDist X (deltaZMod m)) := by
  rfl

theorem convexJoinHomIdDesc_def (X : SSet.{0}) (m : ℕ) [NeZero m] :
    convexJoinHomIdDesc X m =
      ConvexJoin.desc fun _ ↦
        ConvexSpace.AffineMap.id (R := ℝ) (StdSimplex ℝ (X ⟶ deltaZMod m)) := by
  rfl

@[simp]
theorem convexJoinIdDesc_kappa (X : SSet.{0}) (m : ℕ) [NeZero m] (j : ZMod m)
    (q : sDist X (deltaZMod m)) :
    convexJoinIdDesc X m (ConvexJoin.kappa (fun _ : ZMod m ↦ sDist X (deltaZMod m)) j q) = q := by
  simp [convexJoinIdDesc]

@[simp]
theorem convexJoinHomIdDesc_kappa (X : SSet.{0}) (m : ℕ) [NeZero m] (j : ZMod m)
    (Q : StdSimplex ℝ (X ⟶ deltaZMod m)) :
    convexJoinHomIdDesc X m
        (ConvexJoin.kappa (fun _ : ZMod m ↦ StdSimplex ℝ (X ⟶ deltaZMod m)) j Q) = Q := by
  simp [convexJoinHomIdDesc]

@[simp]
theorem convexJoinIdDesc_iConvexComb_kappa (X : SSet.{0}) (m : ℕ) [NeZero m]
    (w : StdSimplex ℝ (ZMod m)) (q : ZMod m → sDist X (deltaZMod m)) :
    convexJoinIdDesc X m
        (iConvexComb w
          (fun j ↦ ConvexJoin.kappa (fun _ : ZMod m ↦ sDist X (deltaZMod m)) j (q j))) =
      iConvexComb w q := by
  rw [(convexJoinIdDesc X m).isAffineMap.map_iConvexComb]
  exact iConvexComb_congr fun j _ ↦ convexJoinIdDesc_kappa X m j (q j)

@[simp]
theorem convexJoinHomIdDesc_iConvexComb_kappa (X : SSet.{0}) (m : ℕ) [NeZero m]
    (w : StdSimplex ℝ (ZMod m)) (Q : ZMod m → StdSimplex ℝ (X ⟶ deltaZMod m)) :
    convexJoinHomIdDesc X m
        (iConvexComb w
          (fun j ↦ ConvexJoin.kappa (fun _ : ZMod m ↦ StdSimplex ℝ (X ⟶ deltaZMod m)) j (Q j))) =
      iConvexComb w Q := by
  rw [(convexJoinHomIdDesc X m).isAffineMap.map_iConvexComb]
  exact iConvexComb_congr fun j _ ↦ convexJoinHomIdDesc_kappa X m j (Q j)

/-- Top projection $\mathrm{sDist}(\Sigma X, \Delta_{\mathbb{Z}_m}) \to
\bigstar_{j \in \mathbb{Z}_m} \mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$ via $s_1^*$. -/
noncomputable def suspConeInlProj (X : SSet.{0}) (hX : IsConnectedSSet X) (m : ℕ) [NeZero m] :
    ConvexSpace.AffineMap ℝ (sDist (suspSSet X) (deltaZMod m))
      (ConvexJoin fun _ : ZMod m ↦ sDist X (deltaZMod m)) :=
  (coneSDistEquiv X hX m).toAffineMap.comp (pullbackMeas (suspInl X) (deltaZMod m))

/-- Left projection $\mathrm{sDist}(\Sigma X, \Delta_{\mathbb{Z}_m}) \to
\bigstar_{j \in \mathbb{Z}_m} \mathrm{sDist}(X, \Delta_{\mathbb{Z}_m})$ via $s_2^*$. -/
noncomputable def suspConeInrProj (X : SSet.{0}) (hX : IsConnectedSSet X) (m : ℕ) [NeZero m] :
    ConvexSpace.AffineMap ℝ (sDist (suspSSet X) (deltaZMod m))
      (ConvexJoin fun _ : ZMod m ↦ sDist X (deltaZMod m)) :=
  (coneSDistEquiv X hX m).toAffineMap.comp (pullbackMeas (suspInr X) (deltaZMod m))

theorem suspConeInlProj_def (X : SSet.{0}) (hX : IsConnectedSSet X) (m : ℕ) [NeZero m] :
    suspConeInlProj X hX m =
      (coneSDistEquiv X hX m).toAffineMap.comp (pullbackMeas (suspInl X) (deltaZMod m)) := by
  rfl

theorem suspConeInrProj_def (X : SSet.{0}) (hX : IsConnectedSSet X) (m : ℕ) [NeZero m] :
    suspConeInrProj X hX m =
      (coneSDistEquiv X hX m).toAffineMap.comp (pullbackMeas (suspInr X) (deltaZMod m)) := by
  rfl

@[simp]
theorem suspConeInlProj_apply (X : SSet.{0}) (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    (p : sDist (suspSSet X) (deltaZMod m)) :
    suspConeInlProj X hX m p =
      coneSDistEquiv X hX m (pullbackMeas (suspInl X) (deltaZMod m) p) := by
  simp only [suspConeInlProj, ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
    ConvexEquiv.toAffineMap_apply]

@[simp]
theorem suspConeInrProj_apply (X : SSet.{0}) (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    (p : sDist (suspSSet X) (deltaZMod m)) :
    suspConeInrProj X hX m p =
      coneSDistEquiv X hX m (pullbackMeas (suspInr X) (deltaZMod m) p) := by
  simp only [suspConeInrProj, ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
    ConvexEquiv.toAffineMap_apply]

/-- Top back-face projection $D(\mathbf{sSet}(\Sigma X, \Delta_{\mathbb{Z}_m})) \to
\bigstar_{j \in \mathbb{Z}_m} D(\mathbf{sSet}(X, \Delta_{\mathbb{Z}_m}))$ via $D(s_1^*)$. -/
noncomputable def suspHomInlProj (X : SSet.{0}) (hX : IsConnectedSSet X) (m : ℕ) [NeZero m] :
    ConvexSpace.AffineMap ℝ (StdSimplex ℝ (suspSSet X ⟶ deltaZMod m))
      (ConvexJoin fun _ : ZMod m ↦ StdSimplex ℝ (X ⟶ deltaZMod m)) :=
  (coneHomStdSimplexJoinEquiv X hX m).toAffineMap.comp
    (StdSimplex.affineMap fun φ : suspSSet X ⟶ deltaZMod m ↦ suspInl X ≫ φ)

/-- Left back-face projection $D(\mathbf{sSet}(\Sigma X, \Delta_{\mathbb{Z}_m})) \to
\bigstar_{j \in \mathbb{Z}_m} D(\mathbf{sSet}(X, \Delta_{\mathbb{Z}_m}))$ via $D(s_2^*)$. -/
noncomputable def suspHomInrProj (X : SSet.{0}) (hX : IsConnectedSSet X) (m : ℕ) [NeZero m] :
    ConvexSpace.AffineMap ℝ (StdSimplex ℝ (suspSSet X ⟶ deltaZMod m))
      (ConvexJoin fun _ : ZMod m ↦ StdSimplex ℝ (X ⟶ deltaZMod m)) :=
  (coneHomStdSimplexJoinEquiv X hX m).toAffineMap.comp
    (StdSimplex.affineMap fun φ : suspSSet X ⟶ deltaZMod m ↦ suspInr X ≫ φ)

theorem convexJoinIdDesc_comp_coneSDistEquiv (X : SSet.{0}) (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] :
    (convexJoinIdDesc X m).comp (coneSDistEquiv X hX m).toAffineMap =
      pullbackMeas (coneIncl X) (deltaZMod m) := by
  apply ConvexSpace.AffineMap.ext; funext p
  have h := DFunLike.congr_fun (pullbackMeas_coneIncl_comp_coneSDistEquiv_symm X hX m)
    (coneSDistEquiv X hX m p)
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexEquiv.toAffineMap_apply,
    ConvexEquiv.symm_apply_apply] at h ⊢
  exact h.symm

theorem convexJoinHomIdDesc_comp_coneHomStdSimplexJoinEquiv (X : SSet.{0})
    (hX : IsConnectedSSet X) (m : ℕ) [NeZero m] :
    (convexJoinHomIdDesc X m).comp (coneHomStdSimplexJoinEquiv X hX m).toAffineMap =
      StdSimplex.affineMap (fun φ : coneSSet X ⟶ deltaZMod m ↦ coneIncl X ≫ φ) := by
  apply ConvexSpace.AffineMap.ext; funext P
  have h := DFunLike.congr_fun
    (pullbackMeas_coneIncl_hom_comp_coneHomStdSimplexJoinEquiv_symm X hX m)
    (coneHomStdSimplexJoinEquiv X hX m P)
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexEquiv.toAffineMap_apply,
    ConvexEquiv.symm_apply_apply] at h ⊢
  exact h.symm

/-- Front face of Proposition `pro:suspencontex` commutes in $\mathbf{Conv}$. -/
theorem suspencontex_front_comm (X : SSet.{0}) (hX : IsConnectedSSet X) (m : ℕ) [NeZero m] :
    (convexJoinIdDesc X m).comp (suspConeInlProj X hX m) =
      (convexJoinIdDesc X m).comp (suspConeInrProj X hX m) := by
  rw [suspConeInlProj, suspConeInrProj, ← ConvexSpace.AffineMap.assoc,
    ← ConvexSpace.AffineMap.assoc, convexJoinIdDesc_comp_coneSDistEquiv]
  apply ConvexSpace.AffineMap.ext; funext p
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, pullbackMeas_apply,
    ← Category.assoc, susp_condition]

/-- Back face of Proposition `pro:suspencontex` commutes in $\mathbf{Conv}$. -/
theorem suspencontex_back_comm (X : SSet.{0}) (hX : IsConnectedSSet X) (m : ℕ) [NeZero m] :
    (convexJoinHomIdDesc X m).comp (suspHomInlProj X hX m) =
      (convexJoinHomIdDesc X m).comp (suspHomInrProj X hX m) := by
  rw [suspHomInlProj, suspHomInrProj, ← ConvexSpace.AffineMap.assoc,
    ← ConvexSpace.AffineMap.assoc, convexJoinHomIdDesc_comp_coneHomStdSimplexJoinEquiv]
  apply StdSimplex.affineMap_ext; intro φ
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, StdSimplex.coe_affineMap,
    StdSimplex.map_single, ← Category.assoc, susp_condition]

/-- Top face of Proposition `pro:suspencontex` commutes in $\mathbf{Conv}$. -/
theorem suspencontex_top_comm (X : SSet.{0}) (hX : IsConnectedSSet X) (m : ℕ) [NeZero m] :
    (suspConeInlProj X hX m).comp (thetaMap (suspSSet X) (deltaZMod m)) =
      (ConvexJoin.map fun _ : ZMod m ↦ thetaMap X (deltaZMod m)).comp
        (suspHomInlProj X hX m) := by
  rw [suspConeInlProj, suspHomInlProj, ConvexSpace.AffineMap.assoc,
    pullbackMeas_comp_thetaMap, ← ConvexSpace.AffineMap.assoc,
    coneSDistEquiv_comp_thetaMap, ConvexSpace.AffineMap.assoc]

/-- Left face of Proposition `pro:suspencontex` commutes in $\mathbf{Conv}$. -/
theorem suspencontex_left_comm (X : SSet.{0}) (hX : IsConnectedSSet X) (m : ℕ) [NeZero m] :
    (suspConeInrProj X hX m).comp (thetaMap (suspSSet X) (deltaZMod m)) =
      (ConvexJoin.map fun _ : ZMod m ↦ thetaMap X (deltaZMod m)).comp
        (suspHomInrProj X hX m) := by
  rw [suspConeInrProj, suspHomInrProj, ConvexSpace.AffineMap.assoc,
    pullbackMeas_comp_thetaMap, ← ConvexSpace.AffineMap.assoc,
    coneSDistEquiv_comp_thetaMap, ConvexSpace.AffineMap.assoc]

/-- Right (and bottom) face of Proposition `pro:suspencontex` commutes in $\mathbf{Conv}$. -/
theorem suspencontex_right_comm (X : SSet.{0}) (m : ℕ) [NeZero m] :
    (convexJoinIdDesc X m).comp (ConvexJoin.map fun _ : ZMod m ↦ thetaMap X (deltaZMod m)) =
      (thetaMap X (deltaZMod m)).comp (convexJoinHomIdDesc X m) := by
  rw [ConvexJoin.desc_unique]; intro j
  apply StdSimplex.affineMap_ext; intro φ
  simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply, ConvexJoin.map_kappa_apply,
    convexJoinIdDesc_kappa, convexJoinHomIdDesc_kappa]

/-- Construct a simplicial distribution on $(\Sigma X, \Delta_{\mathbb{Z}_m})$ from compatible
up-cone and down-cone join elements. -/
noncomputable def suspMk {X : SSet.{0}} (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    (zup zdown : ConvexJoin fun _ : ZMod m ↦ sDist X (deltaZMod m))
    (h : convexJoinIdDesc X m zup = convexJoinIdDesc X m zdown) :
    sDist (suspSSet X) (deltaZMod m) :=
  suspDesc ((coneSDistEquiv X hX m).symm zup) ((coneSDistEquiv X hX m).symm zdown) (by
    have hl := DFunLike.congr_fun (pullbackMeas_coneIncl_comp_coneSDistEquiv_symm X hX m) zup
    have hr := DFunLike.congr_fun (pullbackMeas_coneIncl_comp_coneSDistEquiv_symm X hX m) zdown
    simp only [ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
      ConvexEquiv.toAffineMap_apply, pullbackMeas_apply] at hl hr
    exact hl.trans (h.trans hr.symm))

theorem pullbackMeas_suspInl_suspMk {X : SSet.{0}} (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    (zup zdown : ConvexJoin fun _ : ZMod m ↦ sDist X (deltaZMod m))
    (h : convexJoinIdDesc X m zup = convexJoinIdDesc X m zdown) :
    pullbackMeas (suspInl X) (deltaZMod m) (suspMk hX m zup zdown h) =
      (coneSDistEquiv X hX m).symm zup := by
  rw [pullbackMeas_apply]
  exact suspInl_comp_suspDesc _ _ _

theorem pullbackMeas_suspInr_suspMk {X : SSet.{0}} (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    (zup zdown : ConvexJoin fun _ : ZMod m ↦ sDist X (deltaZMod m))
    (h : convexJoinIdDesc X m zup = convexJoinIdDesc X m zdown) :
    pullbackMeas (suspInr X) (deltaZMod m) (suspMk hX m zup zdown h) =
      (coneSDistEquiv X hX m).symm zdown := by
  rw [pullbackMeas_apply]
  exact suspInr_comp_suspDesc _ _ _

theorem suspConeInlProj_suspMk {X : SSet.{0}} (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    (zup zdown : ConvexJoin fun _ : ZMod m ↦ sDist X (deltaZMod m))
    (h : convexJoinIdDesc X m zup = convexJoinIdDesc X m zdown) :
    suspConeInlProj X hX m (suspMk hX m zup zdown h) = zup := by
  rw [suspConeInlProj, ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
    ConvexEquiv.toAffineMap_apply, pullbackMeas_suspInl_suspMk, ConvexEquiv.apply_symm_apply']

theorem suspConeInrProj_suspMk {X : SSet.{0}} (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    (zup zdown : ConvexJoin fun _ : ZMod m ↦ sDist X (deltaZMod m))
    (h : convexJoinIdDesc X m zup = convexJoinIdDesc X m zdown) :
    suspConeInrProj X hX m (suspMk hX m zup zdown h) = zdown := by
  rw [suspConeInrProj, ConvexSpace.AffineMap.comp_apply, Function.comp_apply,
    ConvexEquiv.toAffineMap_apply, pullbackMeas_suspInr_suspMk, ConvexEquiv.apply_symm_apply']

/-- Uniqueness of the representation `suspMk`. -/
theorem susp_eq_suspMk {X : SSet.{0}} (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    (p : sDist (suspSSet X) (deltaZMod m)) :
    p = suspMk hX m (suspConeInlProj X hX m p) (suspConeInrProj X hX m p)
      (DFunLike.congr_fun (suspencontex_front_comm X hX m) p) := by
  apply sDist_susp_ext
  · rw [pullbackMeas_suspInl_suspMk, suspConeInlProj, ConvexSpace.AffineMap.comp_apply,
      Function.comp_apply, ConvexEquiv.toAffineMap_apply, ConvexEquiv.symm_apply_apply]
  · rw [pullbackMeas_suspInr_suspMk, suspConeInrProj, ConvexSpace.AffineMap.comp_apply,
      Function.comp_apply, ConvexEquiv.toAffineMap_apply, ConvexEquiv.symm_apply_apply]

theorem suspMk_iConvexComb {X : SSet.{0}} (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    {ι : Type*} (w : StdSimplex ℝ ι)
    (zup zdown : ι → ConvexJoin fun _ : ZMod m ↦ sDist X (deltaZMod m))
    (h : ∀ i, convexJoinIdDesc X m (zup i) = convexJoinIdDesc X m (zdown i))
    (hcomb : convexJoinIdDesc X m (iConvexComb w zup) =
      convexJoinIdDesc X m (iConvexComb w zdown)) :
    suspMk hX m (iConvexComb w zup) (iConvexComb w zdown) hcomb =
      iConvexComb w (fun i ↦ suspMk hX m (zup i) (zdown i) (h i)) := by
  apply sDist_susp_ext
  · rw [pullbackMeas_suspInl_suspMk,
      (pullbackMeas (suspInl X) (deltaZMod m)).isAffineMap.map_iConvexComb]
    change _ = iConvexComb w (fun i ↦ pullbackMeas (suspInl X) (deltaZMod m)
      (suspMk hX m (zup i) (zdown i) (h i)))
    simp_rw [pullbackMeas_suspInl_suspMk]
    exact ((coneSDistEquiv X hX m).symm.map_iConvexComb w zup).trans rfl
  · rw [pullbackMeas_suspInr_suspMk,
      (pullbackMeas (suspInr X) (deltaZMod m)).isAffineMap.map_iConvexComb]
    change _ = iConvexComb w (fun i ↦ pullbackMeas (suspInr X) (deltaZMod m)
      (suspMk hX m (zup i) (zdown i) (h i)))
    simp_rw [pullbackMeas_suspInr_suspMk]
    exact ((coneSDistEquiv X hX m).symm.map_iConvexComb w zdown).trans rfl

/-- Universal pullback property of the front square in Proposition `pro:suspencontex` in
$\mathbf{Conv}$. -/
theorem suspSDist_isPullback {X : SSet.{0}} (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    {C : Type*} [ConvexSpace ℝ C]
    (f₁ f₂ : ConvexSpace.AffineMap ℝ C (ConvexJoin fun _ : ZMod m ↦ sDist X (deltaZMod m)))
    (hcomm : (convexJoinIdDesc X m).comp f₁ = (convexJoinIdDesc X m).comp f₂) :
    ∃! u : ConvexSpace.AffineMap ℝ C (sDist (suspSSet X) (deltaZMod m)),
      (suspConeInlProj X hX m).comp u = f₁ ∧ (suspConeInrProj X hX m).comp u = f₂ := by
  refine ⟨⟨fun c ↦ suspMk hX m (f₁ c) (f₂ c) (DFunLike.congr_fun hcomm c),
    { map_sConvexComb := fun w ↦ by
        have h1 : f₁ (ConvexSpace.sConvexComb w) = iConvexComb w f₁ := by
          rw [f₁.isAffineMap.map_sConvexComb]; rfl
        have h2 : f₂ (ConvexSpace.sConvexComb w) = iConvexComb w f₂ := by
          rw [f₂.isAffineMap.map_sConvexComb]; rfl
        have hcomb : convexJoinIdDesc X m (iConvexComb w f₁) =
            convexJoinIdDesc X m (iConvexComb w f₂) := by
          rw [← h1, ← h2]; exact DFunLike.congr_fun hcomm _
        calc suspMk hX m (f₁ (ConvexSpace.sConvexComb w)) (f₂ (ConvexSpace.sConvexComb w)) _
            = suspMk hX m (iConvexComb w f₁) (iConvexComb w f₂) hcomb := by
                apply sDist_susp_ext
                · rw [pullbackMeas_suspInl_suspMk, pullbackMeas_suspInl_suspMk, h1]
                · rw [pullbackMeas_suspInr_suspMk, pullbackMeas_suspInr_suspMk, h2]
          _ = iConvexComb w (fun c ↦ suspMk hX m (f₁ c) (f₂ c) (DFunLike.congr_fun hcomm c)) :=
                suspMk_iConvexComb hX m w f₁ f₂ (fun c ↦ DFunLike.congr_fun hcomm c) hcomb
          _ = ConvexSpace.sConvexComb
                (w.map fun c ↦ suspMk hX m (f₁ c) (f₂ c) (DFunLike.congr_fun hcomm c)) := rfl }⟩,
    ⟨by
        apply ConvexSpace.AffineMap.ext; funext c
        change suspConeInlProj X hX m (suspMk hX m (f₁ c) (f₂ c) (DFunLike.congr_fun hcomm c)) =
          f₁ c
        exact suspConeInlProj_suspMk hX m (f₁ c) (f₂ c) (DFunLike.congr_fun hcomm c),
     by
        apply ConvexSpace.AffineMap.ext; funext c
        change suspConeInrProj X hX m (suspMk hX m (f₁ c) (f₂ c) (DFunLike.congr_fun hcomm c)) =
          f₂ c
        exact suspConeInrProj_suspMk hX m (f₁ c) (f₂ c) (DFunLike.congr_fun hcomm c)⟩,
    ?_⟩
  rintro u ⟨hu₁, hu₂⟩
  apply ConvexSpace.AffineMap.ext; funext c
  rw [susp_eq_suspMk hX m (u c)]
  have hc₁ : suspConeInlProj X hX m (u c) = f₁ c := DFunLike.congr_fun hu₁ c
  have hc₂ : suspConeInrProj X hX m (u c) = f₂ c := DFunLike.congr_fun hu₂ c
  apply sDist_susp_ext
  · change pullbackMeas (suspInl X) (deltaZMod m)
        (suspMk hX m (suspConeInlProj X hX m (u c)) (suspConeInrProj X hX m (u c))
          (DFunLike.congr_fun (suspencontex_front_comm X hX m) (u c))) =
      pullbackMeas (suspInl X) (deltaZMod m)
        (suspMk hX m (f₁ c) (f₂ c) (DFunLike.congr_fun hcomm c))
    rw [pullbackMeas_suspInl_suspMk, pullbackMeas_suspInl_suspMk, hc₁]
  · change pullbackMeas (suspInr X) (deltaZMod m)
        (suspMk hX m (suspConeInlProj X hX m (u c)) (suspConeInrProj X hX m (u c))
          (DFunLike.congr_fun (suspencontex_front_comm X hX m) (u c))) =
      pullbackMeas (suspInr X) (deltaZMod m)
        (suspMk hX m (f₁ c) (f₂ c) (DFunLike.congr_fun hcomm c))
    rw [pullbackMeas_suspInr_suspMk, pullbackMeas_suspInr_suspMk, hc₂]

/-- Construct a suspension distribution from explicit up/down weight simplices and component
families. -/
noncomputable def suspMkComb {X : SSet.{0}} (hX : IsConnectedSSet X) (m : ℕ) [NeZero m]
    (wup wdown : StdSimplex ℝ (ZMod m))
    (pup pdown : ZMod m → sDist X (deltaZMod m))
    (h : iConvexComb wup pup = iConvexComb wdown pdown) :
    sDist (suspSSet X) (deltaZMod m) :=
  suspMk hX m
    (iConvexComb wup (fun j ↦ ConvexJoin.kappa (fun _ : ZMod m ↦ sDist X (deltaZMod m)) j (pup j)))
    (iConvexComb wdown
      (fun j ↦ ConvexJoin.kappa (fun _ : ZMod m ↦ sDist X (deltaZMod m)) j (pdown j)))
    (by rw [convexJoinIdDesc_iConvexComb_kappa, convexJoinIdDesc_iConvexComb_kappa, h])

theorem pullbackMeas_suspInl_suspMkComb {X : SSet.{0}} (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (wup wdown : StdSimplex ℝ (ZMod m))
    (pup pdown : ZMod m → sDist X (deltaZMod m))
    (h : iConvexComb wup pup = iConvexComb wdown pdown) :
    pullbackMeas (suspInl X) (deltaZMod m) (suspMkComb hX m wup wdown pup pdown h) =
      iConvexComb wup (fun j ↦ coneBeta X hX m j (pup j)) := by
  rw [suspMkComb, pullbackMeas_suspInl_suspMk, ConvexEquiv.map_iConvexComb]
  exact iConvexComb_congr fun j _ ↦ coneSDistEquiv_symm_kappa X hX m j (pup j)

theorem pullbackMeas_suspInr_suspMkComb {X : SSet.{0}} (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (wup wdown : StdSimplex ℝ (ZMod m))
    (pup pdown : ZMod m → sDist X (deltaZMod m))
    (h : iConvexComb wup pup = iConvexComb wdown pdown) :
    pullbackMeas (suspInr X) (deltaZMod m) (suspMkComb hX m wup wdown pup pdown h) =
      iConvexComb wdown (fun j ↦ coneBeta X hX m j (pdown j)) := by
  rw [suspMkComb, pullbackMeas_suspInr_suspMk, ConvexEquiv.map_iConvexComb]
  exact iConvexComb_congr fun j _ ↦ coneSDistEquiv_symm_kappa X hX m j (pdown j)

theorem suspConeInlProj_suspMkComb_comp {X : SSet.{0}} (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (wup wdown : StdSimplex ℝ (ZMod m))
    (pup pdown : ZMod m → sDist X (deltaZMod m))
    (h : iConvexComb wup pup = iConvexComb wdown pdown) (j : ZMod m) :
    ((suspConeInlProj X hX m (suspMkComb hX m wup wdown pup pdown h)).comp j) =
      PointedConvex.ofOption (wup.weights j) (wup.weights_nonneg j) (wup.weights_apply_le_one j)
        (fun _ ↦ pup j) := by
  rw [suspMkComb, suspConeInlProj_suspMk, ConvexJoin.comp_iConvexComb]
  exact PointedConvex.iConvexComb_single_ofOne wup _ j (pup j)
    (ConvexJoin.comp_kappa_self (A := fun _ : ZMod m ↦ sDist X (deltaZMod m)) j (pup j))
    (fun i hi _ ↦ ConvexJoin.comp_kappa_ne (Ne.symm hi) _)

theorem suspConeInrProj_suspMkComb_comp {X : SSet.{0}} (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (wup wdown : StdSimplex ℝ (ZMod m))
    (pup pdown : ZMod m → sDist X (deltaZMod m))
    (h : iConvexComb wup pup = iConvexComb wdown pdown) (j : ZMod m) :
    ((suspConeInrProj X hX m (suspMkComb hX m wup wdown pup pdown h)).comp j) =
      PointedConvex.ofOption (wdown.weights j) (wdown.weights_nonneg j)
        (wdown.weights_apply_le_one j) (fun _ ↦ pdown j) := by
  rw [suspMkComb, suspConeInrProj_suspMk, ConvexJoin.comp_iConvexComb]
  exact PointedConvex.iConvexComb_single_ofOne wdown _ j (pdown j)
    (ConvexJoin.comp_kappa_self (A := fun _ : ZMod m ↦ sDist X (deltaZMod m)) j (pdown j))
    (fun i hi _ ↦ ConvexJoin.comp_kappa_ne (Ne.symm hi) _)

/-- Pullback commutes with the group action of deterministic maps on $\mathrm{sDist}$:
$g^*(\psi \cdot q) = (g^* \psi) \cdot g^*(q)$. -/
theorem pullbackMeas_sMapAct {X Y : SSet.{0}} (g : X ⟶ Y) {m : ℕ}
    (ψ : Y ⟶ deltaZMod m) (q : sDist Y (deltaZMod m)) :
    pullbackMeas g (deltaZMod m) (sMapAct ψ q) =
      sMapAct (g ≫ ψ) (pullbackMeas g (deltaZMod m) q) := by
  apply sDist.ext
  intro n x
  rw [pullbackMeas_apply, sMapAct_app]
  change (sMapAct ψ q).app (op ⦋n⦌) (g.app (op ⦋n⦌) x) = _
  rw [sMapAct_app, pullbackMeas_apply]
  rfl

/-- The group action of $\varphi \colon X \to \Delta_{\mathbb{Z}_m}$ preserves indexed convex
combinations. -/
theorem sMapAct_iConvexComb {X : SSet.{0}} {m : ℕ} {ι : Type*}
    (ψ : X ⟶ deltaZMod m) (w : StdSimplex ℝ ι) (f : ι → sDist X (deltaZMod m)) :
    sMapAct ψ (iConvexComb w f) = iConvexComb w (fun i ↦ sMapAct ψ (f i)) := by
  have h := (sMapActConvexEquiv ψ).map_iConvexComb w f
  simp only [sMapActConvexEquiv_apply] at h
  exact h

/-- The group action of $\psi$ on $\delta^\varphi$ equals $\delta^{\psi + \varphi}$. -/
theorem sMapAct_detDist {X : SSet.{0}} {m : ℕ} (ψ φ : X ⟶ deltaZMod m) :
    sMapAct ψ (detDist φ) = detDist (sMapAdd ψ φ) := by
  apply sDist.ext
  intro n x
  rw [sMapAct_def, sDistMul_app, detDist_app, detDist_app, detDist_app,
    distConv_single_add_single, sMapAdd_app]

/-- Any suspension distribution whose up-cone weight at some $j \in \mathbb{Z}_m$ avoids $0$ and
$1$ is not deterministic. -/
theorem not_exists_detDist_suspMkComb_of_weight_ne {X : SSet.{0}} (hX : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (wup wdown : StdSimplex ℝ (ZMod m))
    (pup pdown : ZMod m → sDist X (deltaZMod m))
    (h : iConvexComb wup pup = iConvexComb wdown pdown)
    {j : ZMod m} (hj0 : wup.weights j ≠ 0) (hj1 : wup.weights j ≠ 1) :
    ¬ ∃ φ : suspSSet X ⟶ deltaZMod m, suspMkComb hX m wup wdown pup pdown h = detDist φ := by
  classical
  rintro ⟨φ, hφ⟩
  obtain ⟨x₀⟩ := ((isConnectedSSet_iff X).1 hX).1
  have hpull : pullbackMeas (suspInl X) (deltaZMod m) (suspMkComb hX m wup wdown pup pdown h) =
      detDist (suspInl X ≫ φ) := by
    rw [hφ, pullbackMeas_detDist]
  have hw_lhs : ((coneSDistEquiv X hX m
      (pullbackMeas (suspInl X) (deltaZMod m) (suspMkComb hX m wup wdown pup pdown h))).comp
        j).weight = wup.weights j := by
    rw [← suspConeInlProj_apply, suspConeInlProj_suspMkComb_comp, PointedConvex.ofOption_weight]
  have hw_rhs : ((coneSDistEquiv X hX m (detDist (suspInl X ≫ φ))).comp j).weight = 0 ∨
      ((coneSDistEquiv X hX m (detDist (suspInl X ≫ φ))).comp j).weight = 1 := by
    rw [coneSDistEquiv_comp_weight X hX m _ j x₀]
    let mk1 : (deltaZMod m) _⦋0⦌ → (deltaZMod m) _⦋1⦌ :=
      fun b ↦ Fin.cases (motive := fun _ ↦ ZMod m) j (b : Fin 1 → ZMod m)
    have hmk1_eq : ∀ b : (deltaZMod m) _⦋0⦌,
        Fin.cases (motive := fun _ ↦ ZMod m) j b = mk1 b := fun _ ↦ rfl
    let y₀ : (deltaZMod m) _⦋1⦌ := (suspInl X ≫ φ).app (op ⦋1⦌) (conePairSimplex x₀)
    by_cases hy0 : y₀ 0 = j
    · right
      let b₀ : (deltaZMod m) _⦋0⦌ := fun t ↦ y₀ t.succ
      have hb₀ : mk1 b₀ = y₀ := by
        refine funext fun t ↦ ?_
        cases t using Fin.cases with
        | zero => exact Fin.cases_zero.trans hy0.symm
        | succ u => exact Fin.cases_succ u
      rw [Finset.sum_eq_single b₀]
      · rw [hmk1_eq, hb₀, detDist_prob, ite_eq_left rfl]
      · intro b _ hb
        rw [hmk1_eq, detDist_prob]
        have hne : y₀ ≠ mk1 b := by
          intro heq
          apply hb
          refine funext fun t ↦ ?_
          have ht := congrFun (hb₀.trans heq) t.succ
          exact (Fin.cases_succ t).symm.trans (ht.symm.trans (Fin.cases_succ t))
        exact ite_eq_right hne
      · intro hnu; exact absurd (Finset.mem_univ b₀) hnu
    · left
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [hmk1_eq, detDist_prob]
      have hne : y₀ ≠ mk1 b := fun heq ↦
        hy0 ((congrFun heq 0).trans Fin.cases_zero)
      exact ite_eq_right hne
  have hw_eq := congrArg (fun d : sDist (coneSSet X) (deltaZMod m) ↦
    ((coneSDistEquiv X hX m d).comp j).weight) hpull
  rw [hw_lhs] at hw_eq
  rcases hw_rhs with h0 | h1
  · exact hj0 (hw_eq.trans h0)
  · exact hj1 (hw_eq.trans h1)

/-- For $m \ge 2$, any vertex of the form `suspMkComb` with uniform up-cone weights
$\lambda_j = 1/m$ is contextual. -/
theorem isContextual_of_isVertex_suspMkComb_uniform {X : SSet.{0}} (hX : IsConnectedSSet X)
    {m : ℕ} [NeZero m] (hm : 2 ≤ m) (wdown : StdSimplex ℝ (ZMod m))
    (pup pdown : ZMod m → sDist X (deltaZMod m))
    (h : iConvexComb (uniformStdSimplex (ZMod m)) pup = iConvexComb wdown pdown)
    (hv : IsVertex (suspMkComb hX m (uniformStdSimplex (ZMod m)) wdown pup pdown h)) :
    IsContextual (suspMkComb hX m (uniformStdSimplex (ZMod m)) wdown pup pdown h) := by
  rw [isContextual_iff]
  intro hnc
  obtain ⟨φ, hφ⟩ := (isNoncontextual_and_isVertex_iff_exists_detDist _).1 ⟨hnc, hv⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (by omega)
  have hj0 : (uniformStdSimplex (ZMod m)).weights 0 ≠ 0 := by
    rw [uniformStdSimplex_weights_apply, ZMod.card]
    exact inv_ne_zero hm_pos.ne'
  have hj1 : (uniformStdSimplex (ZMod m)).weights 0 ≠ 1 := by
    rw [uniformStdSimplex_weights_apply, ZMod.card]
    have hm1 : (1 : ℝ) < m := by exact_mod_cast (by omega : 1 < m)
    exact (inv_lt_one_of_one_lt₀ hm1).ne
  exact not_exists_detDist_suspMkComb_of_weight_ne hX m (uniformStdSimplex (ZMod m)) wdown
    pup pdown h hj0 hj1 ⟨φ, hφ⟩

end Papers.arxiv_2412_10963
