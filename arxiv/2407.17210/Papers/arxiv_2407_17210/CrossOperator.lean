module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Convex hull lattices point
   generated", arXiv:2407.17210, https://arxiv.org/abs/2407.17210. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Papers.arxiv_2407_17210.WordLattices
public import Papers.arxiv_2407_17210.PlanarClassification

/-!
# Injective Affine Transfer and the Higher-Dimensional Cross-Operator

Formalization of injective affine invariance of point-generated convex hull lattices and the
Section 5 cross-operator $X * c = X \cup \{a, b\}$ from Carles Cardó, *Convex hull lattices point
generated* (`arXiv:2407.17210v1`):

* Order isomorphism and completion invariance of point-generated convex hull lattices under
  arbitrary injective affine maps (`chLatticeOrderIsoOfAffineInjective`,
  `image_configCompletion_of_affine_injective`, `configEquiv_image_of_affine_injective`).
* Well-definedness of the cross-operator (`exists_unique_inter_of_sOppSide`,
  `crossConfig_equiv_of_same_inter`).
* Sharp finiteness criteria and cardinality bound
  $|\mathscr{K}^{d+1}(X * c)| \le 4|\mathscr{K}^d(X)|$
  for the cross-operator (`crossConfig_chLattice_ncard_le_of_mem_completion`,
  `chLattice_crossConfig_finite_iff_of_mem_completion`,
  `chLattice_crossConfig_finite_of_insert_finite`, `chLattice_crossConfig_dim_one_finite_iff`).

## Formalization Notes

See `README.md#formalization-notes` for the sharp hypothesis analysis of the cross-operator
finiteness lemma ($c \in \overline{X}$ or $\mathscr{K}^d(X \cup \{c\})$ finite, automatic for
$d = 1$, with an explicit $d = 2$, $c \notin \mathrm{ch}(X)$ counterexample in `Spatial.lean`).
-/

public section

namespace Papers.arxiv_2407_17210

open Set

/-! ### Injective affine maps preserve point-generated convex hull lattices -/

section AffineInjectiveTransfer

private def affineInjImageConvex {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F) (A : ConvexLattice E) : ConvexLattice F :=
  mkConvex (f '' (A : Set E)) ((convex_coe A).affine_image f)

@[simp]
private lemma coe_affineInjImageConvex {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F) (A : ConvexLattice E) :
    (affineInjImageConvex f A : Set F) = f '' (A : Set E) :=
  coe_mkConvex _ _

private lemma affineInjImageConvex_bot {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F) :
    affineInjImageConvex f ⊥ = ⊥ := by
  apply SetLike.coe_injective
  simp

private lemma affineInjImageConvex_singleton {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F) (x : E) :
    affineInjImageConvex f (singletonConvex x) = singletonConvex (f x) := by
  apply SetLike.coe_injective
  simp

private lemma affineInjImageConvex_sup {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (f : E →ᵃ[ℝ] F) (A B : ConvexLattice E) :
    affineInjImageConvex f (A ⊔ B) = affineInjImageConvex f A ⊔ affineInjImageConvex f B := by
  apply SetLike.coe_injective
  rw [coe_affineInjImageConvex, coe_sup_convex, coe_sup_convex, coe_affineInjImageConvex,
    coe_affineInjImageConvex, ← image_union, ← f.image_convexHull]

private lemma affineInjImageConvex_inf {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {f : E →ᵃ[ℝ] F} (hf : Function.Injective f)
    (A B : ConvexLattice E) :
    affineInjImageConvex f (A ⊓ B) = affineInjImageConvex f A ⊓ affineInjImageConvex f B := by
  apply SetLike.coe_injective
  rw [coe_affineInjImageConvex, coe_inf_convex, coe_inf_convex, coe_affineInjImageConvex,
    coe_affineInjImageConvex, image_inter hf]

private lemma affineInjImageConvex_le_iff {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {f : E →ᵃ[ℝ] F} (hf : Function.Injective f)
    {A B : ConvexLattice E} :
    affineInjImageConvex f A ≤ affineInjImageConvex f B ↔ A ≤ B := by
  rw [← coe_le_coe, ← coe_le_coe, coe_affineInjImageConvex, coe_affineInjImageConvex,
    image_subset_image_iff hf]

private lemma affineInjImageConvex_mem_chLattice {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] {f : E →ᵃ[ℝ] F} (hf : Function.Injective f) {X : Set E}
    {A : ConvexLattice E} (hA : A ∈ chLattice X) :
    affineInjImageConvex f A ∈ chLattice (f '' X) := by
  refine chLattice_induction
    (P := fun B ↦ affineInjImageConvex f B ∈ chLattice (f '' X)) ?_ ?_ ?_ ?_ hA
  · rw [affineInjImageConvex_bot]; exact bot_mem_chLattice _
  · intro x hx
    rw [affineInjImageConvex_singleton]
    exact singleton_mem_chLattice ⟨x, hx, rfl⟩
  · intro B₁ B₂ _ _ ih₁ ih₂
    rw [affineInjImageConvex_sup]; exact sup_mem_chLattice ih₁ ih₂
  · intro B₁ B₂ _ _ ih₁ ih₂
    rw [affineInjImageConvex_inf hf]; exact inf_mem_chLattice ih₁ ih₂

private lemma exists_mem_chLattice_eq_affineInjImageConvex {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {f : E →ᵃ[ℝ] F}
    (hf : Function.Injective f) {X : Set E} {C : ConvexLattice F}
    (hC : C ∈ chLattice (f '' X)) :
    ∃ A ∈ chLattice X, C = affineInjImageConvex f A := by
  refine chLattice_induction
    (P := fun D ↦ ∃ A ∈ chLattice X, D = affineInjImageConvex f A) ?_ ?_ ?_ ?_ hC
  · exact ⟨⊥, bot_mem_chLattice X, (affineInjImageConvex_bot f).symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨singletonConvex x, singleton_mem_chLattice hx, (affineInjImageConvex_singleton f x).symm⟩
  · rintro D₁ D₂ _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩
    exact ⟨A₁ ⊔ A₂, sup_mem_chLattice hA₁ hA₂, (affineInjImageConvex_sup f A₁ A₂).symm⟩
  · rintro D₁ D₂ _ _ ⟨A₁, hA₁, rfl⟩ ⟨A₂, hA₂, rfl⟩
    exact ⟨A₁ ⊓ A₂, inf_mem_chLattice hA₁ hA₂, (affineInjImageConvex_inf hf A₁ A₂).symm⟩

/-- Any injective affine map induces an order isomorphism between `chLattice X` and
`chLattice (f '' X)`. -/
noncomputable def chLatticeOrderIsoOfAffineInjective {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) (X : Set E) :
    chLattice X ≃o chLattice (f '' X) := by
  let toF (A : chLattice X) : chLattice (f '' X) :=
    ⟨affineInjImageConvex f A.1, affineInjImageConvex_mem_chLattice hf A.2⟩
  have hbij : Function.Bijective toF :=
    ⟨fun A₁ A₂ h ↦ Subtype.ext (le_antisymm
        ((affineInjImageConvex_le_iff hf).mp (le_of_eq (congrArg Subtype.val h)))
        ((affineInjImageConvex_le_iff hf).mp (le_of_eq (congrArg Subtype.val h).symm))),
     fun ⟨C, hC⟩ ↦ by
       obtain ⟨A, hA, rfl⟩ := exists_mem_chLattice_eq_affineInjImageConvex hf hC
       exact ⟨⟨A, hA⟩, rfl⟩⟩
  exact
    { toEquiv := Equiv.ofBijective toF hbij
      map_rel_iff' := fun {A₁ A₂} ↦ by
        change affineInjImageConvex f A₁.1 ≤ affineInjImageConvex f A₂.1 ↔ A₁.1 ≤ A₂.1
        exact affineInjImageConvex_le_iff hf }

/-- Injective affine maps commute with configuration completion:
`f '' configCompletion X = configCompletion (f '' X)`. -/
theorem image_configCompletion_of_affine_injective {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) (X : Set E) :
    f '' configCompletion X = configCompletion (f '' X) := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_configCompletion_iff] at hx ⊢
    rw [← affineInjImageConvex_singleton f x]
    exact affineInjImageConvex_mem_chLattice hf hx
  · intro hy
    rw [mem_configCompletion_iff] at hy
    obtain ⟨A, hA, hAy⟩ := exists_mem_chLattice_eq_affineInjImageConvex hf hy
    have hset : f '' (A : Set E) = {y} := by
      simpa [coe_singletonConvex] using (congrArg (fun B : ConvexLattice F ↦ (B : Set F)) hAy).symm
    have hy_mem : y ∈ f '' (A : Set E) := hset.symm ▸ mem_singleton y
    obtain ⟨x, hxA, rfl⟩ := hy_mem
    have hAx : A = singletonConvex x := by
      apply SetLike.coe_injective
      rw [coe_singletonConvex]
      refine Subset.antisymm (fun x' hx' ↦ ?_) (singleton_subset_iff.mpr hxA)
      have hx'y : f x' ∈ ({f x} : Set F) := hset ▸ ⟨x', hx', rfl⟩
      exact mem_singleton_iff.mpr (hf (mem_singleton_iff.mp hx'y))
    exact ⟨x, mem_configCompletion_iff.mpr (hAx ▸ hA), rfl⟩

/-- Any injective affine map induces a configuration isomorphism `ConfigIso X (f '' X)`. -/
noncomputable def affineInjectiveConfigIso {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) (X : Set E) :
    ConfigIso X (f '' X) := by
  classical
  let toE : X ≃ f '' X :=
    { toFun := fun u ↦ ⟨f u.1, u.1, u.2, rfl⟩
      invFun := fun w ↦ ⟨w.2.choose, w.2.choose_spec.1⟩
      left_inv := fun u ↦
        Subtype.ext (hf (⟨f u.1, u.1, u.2, rfl⟩ : f '' X).2.choose_spec.2)
      right_inv := fun w ↦ Subtype.ext w.2.choose_spec.2 }
  exact
    { toEquiv := toE
      map_rchOperator' := fun A ↦ by
        ext ⟨y, hy⟩
        obtain ⟨x, hxX, rfl⟩ := hy
        have himg_eq : Subtype.val '' (toE '' A) = f '' (Subtype.val '' A) := by
          ext z; simp only [mem_image]
          constructor
          · rintro ⟨_, ⟨u, huA, rfl⟩, rfl⟩
            exact ⟨u.1, ⟨u, huA, rfl⟩, rfl⟩
          · rintro ⟨_, ⟨u, huA, rfl⟩, rfl⟩
            exact ⟨toE u, ⟨u, huA, rfl⟩, rfl⟩
        simp only [mem_image, Subtype.exists]
        constructor
        · rintro ⟨u, huX, hu_rch, hfu⟩
          have hux : u = x := hf (Subtype.ext_iff.mp hfu)
          subst hux
          rw [mem_rchOperator_iff, himg_eq, ← f.image_convexHull]
          exact ⟨u, mem_rchOperator_iff.mp hu_rch, rfl⟩
        · intro hfy
          rw [mem_rchOperator_iff, himg_eq, ← f.image_convexHull, hf.mem_set_image] at hfy
          exact ⟨x, hxX, mem_rchOperator_iff.mpr hfy, rfl⟩ }

/-- Any configuration `X` is equivalent to its image under an injective affine map. -/
theorem configEquiv_image_of_affine_injective {E F : Type*}
    [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (f : E →ᵃ[ℝ] F) (hf : Function.Injective f) (X : Set E) :
    ConfigEquiv X (f '' X) :=
  configEquiv_def.mpr ⟨affineInjectiveConfigIso f hf X⟩

/-- If `chLattice X` is finite, then `X` itself is finite. -/
theorem finite_of_finite_chLattice {E : Type*} [AddCommGroup E] [Module ℝ E] {X : Set E}
    (hfin : Finite (chLattice X)) : X.Finite := by
  let emb : X → chLattice X := fun x ↦ ⟨singletonConvex x.1, singleton_mem_chLattice x.2⟩
  have hemb : Function.Injective emb := fun x y h ↦
    Subtype.ext (singletonConvex_injective (congrArg Subtype.val h))
  exact Set.finite_coe_iff.mp (Finite.of_injective emb hemb)

end AffineInjectiveTransfer

/-! ### Convex hull of a union of two convex sets -/

section ConvexUnionJoin

lemma mem_convexHull_union_of_convex {E : Type*} [AddCommGroup E] [Module ℝ E]
    {U V : Set E} (hU : Convex ℝ U) (hV : Convex ℝ V) {q : E} :
    q ∈ convexHull ℝ (U ∪ V) ↔
      q ∈ U ∨ q ∈ V ∨ ∃ u ∈ U, ∃ v ∈ V, ∃ s : ℝ, 0 < s ∧ s < 1 ∧ q = (1 - s) • u + s • v := by
  let J : Set E :=
    {z | z ∈ U ∨ z ∈ V ∨ ∃ u ∈ U, ∃ v ∈ V, ∃ s : ℝ, 0 < s ∧ s < 1 ∧ z = (1 - s) • u + s • v}
  suffices hJ : Convex ℝ J by
    have heq : convexHull ℝ (U ∪ V) = J := Subset.antisymm
      (convexHull_min (fun x hx ↦ hx.elim Or.inl (Or.inr ∘ Or.inl)) hJ)
      (fun z hz ↦ by
        rcases hz with hzU | hzV | ⟨u, hu, v, hv, s, hs0, hs1, rfl⟩
        · exact subset_convexHull ℝ _ (Or.inl hzU)
        · exact subset_convexHull ℝ _ (Or.inr hzV)
        · exact (convex_convexHull ℝ (U ∪ V)).segment_subset
            (subset_convexHull ℝ _ (Or.inl hu))
            (subset_convexHull ℝ _ (Or.inr hv))
            ⟨1 - s, s, sub_nonneg.mpr hs1.le, hs0.le, sub_add_cancel 1 s, rfl⟩)
    exact Iff.of_eq (congrArg (q ∈ ·) heq)
  intro x hx y hy a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hy
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simpa [ha1] using hx
  -- Uniformly represent `x` and `y` when both `U` and `V` appear
  have join_uv {u₁ u₂ v₁ v₂ : E} {s₁ s₂ : ℝ}
      (hs₁0 : 0 ≤ s₁) (hs₁1 : s₁ ≤ 1) (hs₂0 : 0 ≤ s₂) (hs₂1 : s₂ ≤ 1)
      (hu₁ : s₁ < 1 → u₁ ∈ U) (hu₂ : s₂ < 1 → u₂ ∈ U)
      (hv₁ : 0 < s₁ → v₁ ∈ V) (hv₂ : 0 < s₂ → v₂ ∈ V)
      (hx_eq : x = (1 - s₁) • u₁ + s₁ • v₁) (hy_eq : y = (1 - s₂) • u₂ + s₂ • v₂) :
      a • x + b • y ∈ J := by
    let s := a * s₁ + b * s₂
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s ≤ 1 := by nlinarith
    rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
    · have hs₁_z : s₁ = 0 := by nlinarith
      have hs₂_z : s₂ = 0 := by nlinarith
      refine Or.inl ?_
      have hxy : a • x + b • y = a • u₁ + b • u₂ := by
        rw [hx_eq, hy_eq, hs₁_z, hs₂_z]; module
      rw [hxy]
      exact hU (hu₁ (by linarith)) (hu₂ (by linarith)) ha hb hab
    rcases eq_or_lt_of_le hs1 with hs_one | hs_lt1
    · have hs₁_o : s₁ = 1 := by dsimp [s] at hs_one; nlinarith
      have hs₂_o : s₂ = 1 := by dsimp [s] at hs_one; nlinarith
      refine Or.inr (Or.inl ?_)
      have hxy : a • x + b • y = a • v₁ + b • v₂ := by
        rw [hx_eq, hy_eq, hs₁_o, hs₂_o]; module
      rw [hxy]
      exact hV (hv₁ (by linarith)) (hv₂ (by linarith)) ha hb hab
    · have h1s : 0 < 1 - s := sub_pos.mpr hs_lt1
      have h1s_eq : a * (1 - s₁) + b * (1 - s₂) = 1 - s := by dsimp [s]; linarith
      have hu_mem : ((a * (1 - s₁)) / (1 - s)) • u₁ + ((b * (1 - s₂)) / (1 - s)) • u₂ ∈ U := by
        rcases eq_or_lt_of_le hs₁1 with rfl | h1_lt
        · have hb_eq : b * (1 - s₂) = 1 - s := by linarith
          have hs₂_lt : s₂ < 1 := by nlinarith
          simp only [sub_self, mul_zero, zero_div, zero_smul, zero_add, hb_eq, div_self h1s.ne',
            one_smul]
          exact hu₂ hs₂_lt
        rcases eq_or_lt_of_le hs₂1 with rfl | h2_lt
        · have ha_eq : a * (1 - s₁) = 1 - s := by linarith
          simp only [sub_self, mul_zero, zero_div, zero_smul, add_zero, ha_eq, div_self h1s.ne',
            one_smul]
          exact hu₁ h1_lt
        · exact hU (hu₁ h1_lt) (hu₂ h2_lt) (by positivity) (by positivity)
            (by rw [← add_div, h1s_eq, div_self h1s.ne'])
      have hv_mem : ((a * s₁) / s) • v₁ + ((b * s₂) / s) • v₂ ∈ V := by
        rcases eq_or_lt_of_le hs₁0 with hs₁_z | h1_gt
        · have hb_eq : b * s₂ = s := by dsimp [s]; rw [← hs₁_z]; ring
          have hs₂_gt : 0 < s₂ := by nlinarith
          simp only [← hs₁_z, mul_zero, zero_div, zero_smul, zero_add, hb_eq,
            div_self hs_pos.ne', one_smul]
          exact hv₂ hs₂_gt
        rcases eq_or_lt_of_le hs₂0 with hs₂_z | h2_gt
        · have ha_eq : a * s₁ = s := by dsimp [s]; rw [← hs₂_z]; ring
          simp only [← hs₂_z, mul_zero, zero_div, zero_smul, add_zero, ha_eq,
            div_self hs_pos.ne', one_smul]
          exact hv₁ h1_gt
        · exact hV (hv₁ h1_gt) (hv₂ h2_gt) (by positivity) (by positivity)
            (by rw [← add_div, div_self hs_pos.ne'])
      refine Or.inr (Or.inr ⟨_, hu_mem, _, hv_mem, s, hs_pos, hs_lt1, ?_⟩)
      have c1 : (1 - s) * (a * (1 - s₁) / (1 - s)) = a * (1 - s₁) := mul_div_cancel₀ _ h1s.ne'
      have c2 : (1 - s) * (b * (1 - s₂) / (1 - s)) = b * (1 - s₂) := mul_div_cancel₀ _ h1s.ne'
      have c3 : s * (a * s₁ / s) = a * s₁ := mul_div_cancel₀ _ hs_pos.ne'
      have c4 : s * (b * s₂ / s) = b * s₂ := mul_div_cancel₀ _ hs_pos.ne'
      simp only [hx_eq, hy_eq, smul_add, smul_smul, c1, c2, c3, c4]
      abel
  rcases hx with hxU | hxV | ⟨u₁, hu₁, v₁, hv₁, s₁, hs₁0, hs₁1, hx_eq⟩ <;>
    rcases hy with hyU | hyV | ⟨u₂, hu₂, v₂, hv₂, s₂, hs₂0, hs₂1, hy_eq⟩
  · exact Or.inl (hU hxU hyU ha hb hab)
  · exact Or.inr (Or.inr ⟨x, hxU, y, hyV, b, hb_pos, by linarith,
      by rw [show 1 - b = a by linarith]⟩)
  · exact join_uv (v₁ := 0) le_rfl zero_le_one hs₂0.le hs₂1.le (fun _ ↦ hxU) (fun _ ↦ hu₂)
      (fun h ↦ absurd h (lt_irrefl 0)) (fun _ ↦ hv₂) (by simp) hy_eq
  · exact Or.inr (Or.inr ⟨y, hyU, x, hxV, a, ha_pos, by linarith,
      by rw [show 1 - a = b by linarith, add_comm]⟩)
  · exact Or.inr (Or.inl (hV hxV hyV ha hb hab))
  · exact join_uv (u₁ := 0) zero_le_one le_rfl hs₂0.le hs₂1.le (fun h ↦ absurd h (lt_irrefl 1))
      (fun _ ↦ hu₂) (fun _ ↦ hxV) (fun _ ↦ hv₂) (by simp) hy_eq
  · exact join_uv (v₂ := 0) hs₁0.le hs₁1.le le_rfl zero_le_one (fun _ ↦ hu₁) (fun _ ↦ hyU)
      (fun _ ↦ hv₁) (fun h ↦ absurd h (lt_irrefl 0)) hx_eq (by simp)
  · exact join_uv (u₂ := 0) hs₁0.le hs₁1.le zero_le_one le_rfl (fun _ ↦ hu₁)
      (fun h ↦ absurd h (lt_irrefl 1)) (fun _ ↦ hv₁) (fun _ ↦ hyV) hx_eq (by simp)
  · exact join_uv hs₁0.le hs₁1.le hs₂0.le hs₂1.le (fun _ ↦ hu₁) (fun _ ↦ hu₂)
      (fun _ ↦ hv₁) (fun _ ↦ hv₂) hx_eq hy_eq

end ConvexUnionJoin

/-! ### Cross-operator well-definedness and finiteness analysis -/

section CrossOperator

/-- If two points `a, b` lie on strictly opposite sides of an affine subspace $\pi$, then the
segment `ab` meets $\pi$ in a unique point `c`, with $a{-}c{-}b$. -/
theorem exists_unique_inter_of_sOppSide {E : Type*} [AddCommGroup E] [Module ℝ E]
    {π : AffineSubspace ℝ E} {a b : E} (h : π.SOppSide a b) :
    ∃ c : E, segment ℝ a b ∩ (π : Set E) = {c} ∧ Sbtw ℝ a c b := by
  obtain ⟨c, hcπ, hsbtw⟩ := h.exists_sbtw
  refine ⟨c, Subset.antisymm (fun q ⟨hq_seg, hqπ⟩ ↦ ?_)
    (singleton_subset_iff.mpr ⟨hsbtw.wbtw.mem_segment, hcπ⟩), hsbtw⟩
  rw [mem_singleton_iff]
  by_contra hqc
  have hab : a ≠ b := hsbtw.left_ne_right
  have hc_sp : c ∈ affineSpan ℝ ({a, b} : Set E) :=
    ((AffineSubspace.convex _).segment_subset
      (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))) hsbtw.wbtw.mem_segment
  have hq_sp : q ∈ affineSpan ℝ ({a, b} : Set E) :=
    ((AffineSubspace.convex _).segment_subset
      (subset_affineSpan ℝ _ (by simp)) (subset_affineSpan ℝ _ (by simp))) hq_seg
  have hcol : Collinear ℝ ({a, b, c, q} : Set E) :=
    (collinear_affineSpan_pair a b).subset (by
      rintro z (rfl | rfl | rfl | rfl)
      exacts [subset_affineSpan ℝ _ (by simp), subset_affineSpan ℝ _ (by simp), hc_sp, hq_sp])
  have hspan_eq : affineSpan ℝ ({c, q} : Set E) = affineSpan ℝ ({a, b} : Set E) :=
    (hcol.affineSpan_eq_of_ne (by simp) (by simp) (Ne.symm hqc)).trans
      (hcol.affineSpan_eq_of_ne (by simp) (by simp) hab).symm
  have ha_sp : a ∈ affineSpan ℝ ({c, q} : Set E) :=
    hspan_eq.symm ▸ subset_affineSpan ℝ ({a, b} : Set E) (by simp)
  have hsub_π : affineSpan ℝ ({c, q} : Set E) ≤ π :=
    affineSpan_le.mpr (by rintro z (rfl | rfl); exacts [hcπ, hqπ])
  exact h.2.1 (hsub_π ha_sp)

private lemma IsCrossSetup.mem_both {d : ℕ}
    {π : AffineSubspace ℝ (EuclideanSpaceDim (d + 1))}
    {X : Set (EuclideanSpaceDim (d + 1))} {a b c : EuclideanSpaceDim (d + 1)}
    (hs : IsCrossSetup d π X a b c) :
    c ∈ segment ℝ a b ∧ c ∈ (π : Set (EuclideanSpaceDim (d + 1))) :=
  (Set.ext_iff.mp hs.inter_eq c).mpr (mem_singleton c)

private lemma exists_cross_functional {d : ℕ}
    {π : AffineSubspace ℝ (EuclideanSpaceDim (d + 1))}
    {X : Set (EuclideanSpaceDim (d + 1))} {a b c : EuclideanSpaceDim (d + 1)}
    (hs : IsCrossSetup d π X a b c) :
    ∃ (ℓ : EuclideanSpaceDim (d + 1) →ₗ[ℝ] ℝ) (t : ℝ),
      0 < t ∧ t < 1 ∧ c = (1 - t) • a + t • b ∧ c ∈ (π : Set _) ∧
      (∀ z, z ∈ (π : Set _) ↔ ℓ (z - c) = 0) ∧
      ℓ (a - c) = 1 ∧ ℓ (b - c) = -((1 - t) / t) := by
  have hc_both := hs.mem_both
  have ha_not : a ∉ (π : Set _) := hs.opp_side.2.1
  have hb_not : b ∉ (π : Set _) := hs.opp_side.2.2
  obtain ⟨t, ⟨ht0, ht1⟩, htc⟩ := (segment_eq_image ℝ a b).subset hc_both.1
  have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h0 ↦
    ha_not ((by simpa [← h0] using htc : a = c) ▸ hc_both.2)
  have ht_lt1 : t < 1 := lt_of_le_of_ne ht1 fun h1 ↦
    hb_not ((by simpa [h1] using htc : b = c) ▸ hc_both.2)
  let W := π.direction
  have hdim_tot : Module.finrank ℝ (EuclideanSpaceDim (d + 1)) = d + 1 :=
    finrank_euclideanSpace_fin
  have hdim_orth : Module.finrank ℝ Wᗮ = 1 := by
    have hsum := W.finrank_add_finrank_orthogonal
    rw [hs.finrank_plane, hdim_tot] at hsum
    omega
  have hnt : Nontrivial Wᗮ := Module.finrank_pos_iff.mp (by rw [hdim_orth]; exact zero_lt_one)
  obtain ⟨⟨n, hnW⟩, hn0⟩ := exists_ne (0 : Wᗮ)
  have hn_ne : (n : EuclideanSpaceDim (d + 1)) ≠ 0 := fun h ↦ hn0 (Subtype.ext h)
  have hspan_n : Submodule.span ℝ ({n} : Set (EuclideanSpaceDim (d + 1))) = Wᗮ :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (singleton_subset_iff.mpr hnW))
      ((finrank_span_singleton hn_ne).trans hdim_orth.symm)
  have hW_mem (v : EuclideanSpaceDim (d + 1)) : v ∈ W ↔ inner ℝ n v = 0 := by
    rw [← W.orthogonal_orthogonal, Submodule.mem_orthogonal]
    constructor
    · intro hv
      exact hv n hnW
    · intro hnv u huW
      rw [← hspan_n, Submodule.mem_span_singleton] at huW
      obtain ⟨r, rfl⟩ := huW
      rw [inner_smul_left]
      simp [hnv]
  let φ : EuclideanSpaceDim (d + 1) →ₗ[ℝ] ℝ :=
    { toFun := fun v ↦ inner ℝ n v
      map_add' := fun u v ↦ inner_add_right n u v
      map_smul' := fun r v ↦ by simp [inner_smul_right] }
  have hφ_apply (v : EuclideanSpaceDim (d + 1)) : φ v = inner ℝ n v := rfl
  have hπ_iff (z : EuclideanSpaceDim (d + 1)) : z ∈ (π : Set _) ↔ φ (z - c) = 0 := by
    change (z ∈ π) ↔ inner ℝ n (z - c) = 0
    rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hc_both.2, vsub_eq_sub, hW_mem]
  have hφa_ne : φ (a - c) ≠ 0 := mt (hπ_iff a).mpr ha_not
  let ℓ : EuclideanSpaceDim (d + 1) →ₗ[ℝ] ℝ := (φ (a - c))⁻¹ • φ
  refine ⟨ℓ, t, ht_pos, ht_lt1, htc.symm, hc_both.2, fun z ↦ ?_, ?_, ?_⟩
  · simp only [ℓ, LinearMap.smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero, hφa_ne, false_or]
    exact hπ_iff z
  · simp only [ℓ, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hφa_ne]
  · have hlin : (1 - t) • (a - c) + t • (b - c) = 0 := by rw [← htc]; module
    have happ := congrArg ℓ hlin
    simp only [map_add, map_smul, map_zero, smul_eq_mul] at happ
    have hℓa : ℓ (a - c) = 1 := by
      simp only [ℓ, LinearMap.smul_apply, smul_eq_mul, inv_mul_cancel₀ hφa_ne]
    rw [hℓa, mul_one] at happ
    field_simp [ht_pos.ne']
    linarith

private lemma cone_mem_iff_of_linear {E : Type*} [AddCommGroup E] [Module ℝ E]
    (ℓ : E →ₗ[ℝ] ℝ) {c p : E} {U : Set E} (hU : Convex ℝ U)
    (hU0 : ∀ u ∈ U, ℓ (u - c) = 0) (hp : ℓ (p - c) ≠ 0) {q : E} :
    q ∈ convexHull ℝ (insert p U) ↔
      (ℓ (q - c) = 0 ∧ q ∈ U) ∨ (q = p) ∨
      (∃ s : ℝ, 0 < s ∧ s < 1 ∧ ℓ (q - c) = s * ℓ (p - c) ∧
        (1 - s)⁻¹ • (q - s • p) ∈ U) := by
  have heq : insert p U = U ∪ {p} := by ext; simp
  rw [heq, mem_convexHull_union_of_convex hU (convex_singleton p)]
  simp only [mem_singleton_iff]
  constructor
  · rintro (hqU | rfl | ⟨u, huU, v, hvp, s, hs0, hs1, rfl⟩)
    · exact Or.inl ⟨hU0 q hqU, hqU⟩
    · exact Or.inr (Or.inl rfl)
    · subst v
      refine Or.inr (Or.inr ⟨s, hs0, hs1, ?_, ?_⟩)
      · have hsub : (1 - s) • u + s • p - c = (1 - s) • (u - c) + s • (p - c) := by module
        rw [hsub, map_add, map_smul, map_smul, hU0 u huU, smul_zero, zero_add, smul_eq_mul]
      · have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs1).ne'
        have hcalc : (1 - s)⁻¹ • ((1 - s) • u + s • p - s • p) = u := by
          rw [add_sub_cancel_right, inv_smul_smul₀ h1s]
        rw [hcalc]; exact huU
  · rintro (⟨_, hqU⟩ | rfl | ⟨s, hs0, hs1, _, hu_mem⟩)
    · exact Or.inl hqU
    · exact Or.inr (Or.inl rfl)
    · refine Or.inr (Or.inr ⟨(1 - s)⁻¹ • (q - s • p), hu_mem, p, rfl, s, hs0, hs1, ?_⟩)
      have h1s : 1 - s ≠ 0 := (sub_pos.mpr hs1).ne'
      rw [smul_inv_smul₀ h1s]
      abel

private lemma convexHull_insert_ab_eq_union_cones {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b c : E} {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (htc : c = (1 - t) • a + t • b)
    {U : Set E} (hU : Convex ℝ U) (hcU : c ∈ U) :
    convexHull ℝ (U ∪ {a, b}) = convexHull ℝ (insert a U) ∪ convexHull ℝ (insert b U) := by
  refine Subset.antisymm (convexHull_min ?_ ?_) ?_
  · rintro z (hzU | rfl | rfl)
    · exact Or.inl (subset_convexHull ℝ _ (Or.inr hzU))
    · exact Or.inl (subset_convexHull ℝ _ (Or.inl rfl))
    · exact Or.inr (subset_convexHull ℝ _ (Or.inl rfl))
  · -- Show the union of the two cones is convex because `c ∈ U` absorbs `a`-`b` combinations
    have cone_rep {p z : E} (hz : z ∈ convexHull ℝ (insert p U)) :
        ∃ u ∈ U, ∃ α : ℝ, 0 ≤ α ∧ α ≤ 1 ∧ z = (1 - α) • u + α • p := by
      have heq : insert p U = U ∪ {p} := by ext; simp
      rw [heq, mem_convexHull_union_of_convex hU (convex_singleton p)] at hz
      rcases hz with hzU | rfl | ⟨u, huU, v, hvp, s, hs0, hs1, rfl⟩
      · exact ⟨z, hzU, 0, le_rfl, zero_le_one, by simp⟩
      · exact ⟨c, hcU, 1, zero_le_one, le_rfl, by simp⟩
      · subst v; exact ⟨u, huU, s, hs0.le, hs1.le, rfl⟩
    intro x hx y hy r₁ r₂ hr₁ hr₂ hrsum
    have step {x y : E} (hx_c : x ∈ convexHull ℝ (insert a U))
        (hy_c : y ∈ convexHull ℝ (insert b U)) {w₁ w₂ : ℝ}
        (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hwsum : w₁ + w₂ = 1) :
        w₁ • x + w₂ • y ∈ convexHull ℝ (insert a U) ∪ convexHull ℝ (insert b U) := by
      obtain ⟨u₁, hu₁, α, hα0, hα1, rfl⟩ := cone_rep hx_c
      obtain ⟨u₂, hu₂, γ, hγ0, hγ1, rfl⟩ := cone_rep hy_c
      let A := w₁ * α
      let B := w₂ * γ
      let W₁ := w₁ * (1 - α)
      let W₂ := w₂ * (1 - γ)
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      by_cases hcmp : t * A ≥ (1 - t) * B
      · -- Eliminate `b` via `((1 - t)/t) B • a + B • b = (B / t) • c`
        left
        let α' := A - (1 - t) / t * B
        have hα'0 : 0 ≤ α' := by
          dsimp [α']; rw [div_mul_eq_mul_div, sub_nonneg, div_le_iff₀ ht0]; linarith
        have hα'1 : α' ≤ 1 := by
          have hsum4 : W₁ + W₂ + A + B = 1 := by dsimp [W₁, W₂, A, B]; nlinarith
          have hW : 0 ≤ W₁ + W₂ := by dsimp [W₁, W₂]; nlinarith
          have hBt : 0 ≤ (1 - t) / t * B := by dsimp [B]; positivity
          have hB_nn : 0 ≤ B := by dsimp [B]; positivity
          dsimp [α']; linarith
        rcases eq_or_lt_of_le (show α' ≤ 1 from hα'1) with hα'_one | hα'_lt1
        · have hB0 : B = 0 := by
            have hsum4 : W₁ + W₂ + A + B = 1 := by dsimp [W₁, W₂, A, B]; nlinarith
            have hW1 : 0 ≤ W₁ := by dsimp [W₁]; nlinarith
            have hW2 : 0 ≤ W₂ := by dsimp [W₂]; nlinarith
            have hBt : 0 ≤ (1 - t) / t * B := by dsimp [B]; positivity
            have hB_nn : 0 ≤ B := by dsimp [B]; positivity
            dsimp [α'] at hα'_one
            linarith
          have hA1 : A = 1 := by dsimp [α'] at hα'_one; rw [hB0] at hα'_one; linarith
          have hW1 : W₁ = 0 := by
            have hsum4 : W₁ + W₂ + A + B = 1 := by dsimp [W₁, W₂, A, B]; nlinarith
            have : 0 ≤ W₁ := by dsimp [W₁]; nlinarith
            have : 0 ≤ W₂ := by dsimp [W₂]; nlinarith
            linarith
          have hW2 : W₂ = 0 := by
            have hsum4 : W₁ + W₂ + A + B = 1 := by dsimp [W₁, W₂, A, B]; nlinarith
            linarith
          have heq_a : w₁ • ((1 - α) • u₁ + α • a) + w₂ • ((1 - γ) • u₂ + γ • b) = a := by
            calc w₁ • ((1 - α) • u₁ + α • a) + w₂ • ((1 - γ) • u₂ + γ • b)
                = W₁ • u₁ + W₂ • u₂ + A • a + B • b := by dsimp [W₁, W₂, A, B]; module
              _ = a := by rw [hW1, hW2, hA1, hB0]; simp
          rw [heq_a]; exact subset_convexHull ℝ _ (Or.inl rfl)
        · have hden : 0 < 1 - α' := sub_pos.mpr hα'_lt1
          let wc := B / t
          have hsum_u : W₁ + W₂ + wc = 1 - α' := by
            have hsum4 : W₁ + W₂ + A + B = 1 := by dsimp [W₁, W₂, A, B]; nlinarith
            calc W₁ + W₂ + wc = (1 - A - B) + B / t := by dsimp [wc]; linarith [hsum4]
              _ = 1 - α' := by dsimp [α']; field_simp [ht0.ne']; ring
          let u_comb := (W₁ / (1 - α')) • u₁ + (W₂ / (1 - α')) • u₂ + (wc / (1 - α')) • c
          have hu_comb : u_comb ∈ U := by
            have hw10 : 0 ≤ W₁ / (1 - α') := by dsimp [W₁]; positivity
            have hw20 : 0 ≤ W₂ / (1 - α') := by dsimp [W₂]; positivity
            have hwc0 : 0 ≤ wc / (1 - α') := by dsimp [wc, B]; positivity
            have hw123 : W₁ / (1 - α') + W₂ / (1 - α') + wc / (1 - α') = 1 := by
              rw [← add_div, ← add_div, hsum_u, div_self hden.ne']
            by_cases hw12_z : W₁ / (1 - α') + W₂ / (1 - α') = 0
            · have hw1_z : W₁ / (1 - α') = 0 := by linarith
              have hw2_z : W₂ / (1 - α') = 0 := by linarith
              have hwc_o : wc / (1 - α') = 1 := by linarith
              simpa [u_comb, hw1_z, hw2_z, hwc_o] using hcU
            · have hw12_pos : 0 < W₁ / (1 - α') + W₂ / (1 - α') :=
                lt_of_le_of_ne (add_nonneg hw10 hw20) (Ne.symm hw12_z)
              let S12 := W₁ / (1 - α') + W₂ / (1 - α')
              have hu12 : ((W₁ / (1 - α')) / S12) • u₁ + ((W₂ / (1 - α')) / S12) • u₂ ∈ U :=
                hU hu₁ hu₂ (by positivity) (by positivity)
                  (by rw [← add_div, div_self hw12_pos.ne'])
              have hcomb2 : S12 • (((W₁ / (1 - α')) / S12) • u₁ +
                  ((W₂ / (1 - α')) / S12) • u₂) + (wc / (1 - α')) • c ∈ U :=
                hU hu12 hcU hw12_pos.le hwc0 hw123
              have heq_u : S12 • (((W₁ / (1 - α')) / S12) • u₁ +
                  ((W₂ / (1 - α')) / S12) • u₂) + (wc / (1 - α')) • c = u_comb := by
                rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hw12_pos.ne',
                  mul_div_cancel₀ _ hw12_pos.ne']
              rwa [← heq_u]
          have hfinal :
              w₁ • ((1 - α) • u₁ + α • a) + w₂ • ((1 - γ) • u₂ + γ • b) =
                (1 - α') • u_comb + α' • a := by
            have hbc : wc • c = ((1 - t) / t * B) • a + B • b := by
              rw [htc, smul_add, smul_smul, smul_smul]
              dsimp [wc]
              have h1 : B / t * (1 - t) = (1 - t) / t * B := by ring
              have h2 : B / t * t = B := div_mul_cancel₀ B ht0.ne'
              rw [h1, h2]
            calc w₁ • ((1 - α) • u₁ + α • a) + w₂ • ((1 - γ) • u₂ + γ • b)
                = W₁ • u₁ + W₂ • u₂ + (((1 - t) / t * B) • a + B • b) + α' • a := by
                    dsimp [W₁, W₂, A, B, α']; module
              _ = W₁ • u₁ + W₂ • u₂ + wc • c + α' • a := by rw [← hbc]
              _ = (1 - α') • u_comb + α' • a := by
                    dsimp [u_comb]
                    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
                      mul_div_cancel₀ _ hden.ne', mul_div_cancel₀ _ hden.ne',
                      mul_div_cancel₀ _ hden.ne']
          rw [hfinal]
          exact (convex_convexHull ℝ (insert a U)).segment_subset
            (subset_convexHull ℝ _ (Or.inr hu_comb))
            (subset_convexHull ℝ _ (Or.inl rfl))
            ⟨1 - α', α', hden.le, hα'0, sub_add_cancel 1 α', rfl⟩
      · -- Symmetric case: eliminate `a` via `A • a + (t/(1 - t)) A • b = (A / (1 - t)) • c`
        right
        have hlt : t * A < (1 - t) * B := not_le.mp hcmp
        let γ' := B - t / (1 - t) * A
        have hγ'0 : 0 < γ' := by
          dsimp [γ']; rw [div_mul_eq_mul_div, sub_pos, div_lt_iff₀ h1t]; linarith
        have hγ'1 : γ' ≤ 1 := by
          have hsum4 : W₁ + W₂ + A + B = 1 := by dsimp [W₁, W₂, A, B]; nlinarith
          have hW : 0 ≤ W₁ + W₂ := by dsimp [W₁, W₂]; nlinarith
          have hAt : 0 ≤ t / (1 - t) * A := by dsimp [A]; positivity
          have hA_nn : 0 ≤ A := by dsimp [A]; positivity
          dsimp [γ']; linarith
        rcases eq_or_lt_of_le hγ'1 with hγ'_one | hγ'_lt1
        · have hA0 : A = 0 := by
            have hsum4 : W₁ + W₂ + A + B = 1 := by dsimp [W₁, W₂, A, B]; nlinarith
            have : 0 ≤ W₁ := by dsimp [W₁]; nlinarith
            have : 0 ≤ W₂ := by dsimp [W₂]; nlinarith
            have : 0 ≤ t / (1 - t) * A := by dsimp [A]; positivity
            have : 0 ≤ A := by dsimp [A]; positivity
            dsimp [γ'] at hγ'_one; linarith
          have hB1 : B = 1 := by dsimp [γ'] at hγ'_one; rw [hA0] at hγ'_one; linarith
          have hW1 : W₁ = 0 := by
            have hsum4 : W₁ + W₂ + A + B = 1 := by dsimp [W₁, W₂, A, B]; nlinarith
            have : 0 ≤ W₁ := by dsimp [W₁]; nlinarith
            have : 0 ≤ W₂ := by dsimp [W₂]; nlinarith
            linarith
          have hW2 : W₂ = 0 := by
            have hsum4 : W₁ + W₂ + A + B = 1 := by dsimp [W₁, W₂, A, B]; nlinarith
            linarith
          have heq_b : w₁ • ((1 - α) • u₁ + α • a) + w₂ • ((1 - γ) • u₂ + γ • b) = b := by
            calc w₁ • ((1 - α) • u₁ + α • a) + w₂ • ((1 - γ) • u₂ + γ • b)
                = W₁ • u₁ + W₂ • u₂ + A • a + B • b := by dsimp [W₁, W₂, A, B]; module
              _ = b := by rw [hW1, hW2, hA0, hB1]; simp
          rw [heq_b]; exact subset_convexHull ℝ _ (Or.inl rfl)
        · have hden : 0 < 1 - γ' := sub_pos.mpr hγ'_lt1
          let wc := A / (1 - t)
          have hsum_u : W₁ + W₂ + wc = 1 - γ' := by
            have hsum4 : W₁ + W₂ + A + B = 1 := by dsimp [W₁, W₂, A, B]; nlinarith
            calc W₁ + W₂ + wc = (1 - A - B) + A / (1 - t) := by dsimp [wc]; linarith [hsum4]
              _ = 1 - γ' := by dsimp [γ']; field_simp [h1t.ne']; ring
          let u_comb := (W₁ / (1 - γ')) • u₁ + (W₂ / (1 - γ')) • u₂ + (wc / (1 - γ')) • c
          have hu_comb : u_comb ∈ U := by
            have hw10 : 0 ≤ W₁ / (1 - γ') := by dsimp [W₁]; positivity
            have hw20 : 0 ≤ W₂ / (1 - γ') := by dsimp [W₂]; positivity
            have hwc0 : 0 ≤ wc / (1 - γ') := by dsimp [wc, A]; positivity
            have hw123 : W₁ / (1 - γ') + W₂ / (1 - γ') + wc / (1 - γ') = 1 := by
              rw [← add_div, ← add_div, hsum_u, div_self hden.ne']
            by_cases hw12_z : W₁ / (1 - γ') + W₂ / (1 - γ') = 0
            · have hw1_z : W₁ / (1 - γ') = 0 := by linarith
              have hw2_z : W₂ / (1 - γ') = 0 := by linarith
              have hwc_o : wc / (1 - γ') = 1 := by linarith
              simpa [u_comb, hw1_z, hw2_z, hwc_o] using hcU
            · have hw12_pos : 0 < W₁ / (1 - γ') + W₂ / (1 - γ') :=
                lt_of_le_of_ne (add_nonneg hw10 hw20) (Ne.symm hw12_z)
              let S12 := W₁ / (1 - γ') + W₂ / (1 - γ')
              have hu12 : ((W₁ / (1 - γ')) / S12) • u₁ + ((W₂ / (1 - γ')) / S12) • u₂ ∈ U :=
                hU hu₁ hu₂ (by positivity) (by positivity)
                  (by rw [← add_div, div_self hw12_pos.ne'])
              have hcomb2 : S12 • (((W₁ / (1 - γ')) / S12) • u₁ +
                  ((W₂ / (1 - γ')) / S12) • u₂) + (wc / (1 - γ')) • c ∈ U :=
                hU hu12 hcU hw12_pos.le hwc0 hw123
              have heq_u : S12 • (((W₁ / (1 - γ')) / S12) • u₁ +
                  ((W₂ / (1 - γ')) / S12) • u₂) + (wc / (1 - γ')) • c = u_comb := by
                rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hw12_pos.ne',
                  mul_div_cancel₀ _ hw12_pos.ne']
              rwa [← heq_u]
          have hfinal :
              w₁ • ((1 - α) • u₁ + α • a) + w₂ • ((1 - γ) • u₂ + γ • b) =
                (1 - γ') • u_comb + γ' • b := by
            have hac : wc • c = A • a + (t / (1 - t) * A) • b := by
              rw [htc, smul_add, smul_smul, smul_smul]
              dsimp [wc]
              have h1 : A / (1 - t) * (1 - t) = A := div_mul_cancel₀ A h1t.ne'
              have h2 : A / (1 - t) * t = t / (1 - t) * A := by ring
              rw [h1, h2]
            calc w₁ • ((1 - α) • u₁ + α • a) + w₂ • ((1 - γ) • u₂ + γ • b)
                = W₁ • u₁ + W₂ • u₂ + (A • a + (t / (1 - t) * A) • b) + γ' • b := by
                    dsimp [W₁, W₂, A, B, γ']; module
              _ = W₁ • u₁ + W₂ • u₂ + wc • c + γ' • b := by rw [← hac]
              _ = (1 - γ') • u_comb + γ' • b := by
                    dsimp [u_comb]
                    rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul,
                      mul_div_cancel₀ _ hden.ne', mul_div_cancel₀ _ hden.ne',
                      mul_div_cancel₀ _ hden.ne']
          rw [hfinal]
          exact (convex_convexHull ℝ (insert b U)).segment_subset
            (subset_convexHull ℝ _ (Or.inr hu_comb))
            (subset_convexHull ℝ _ (Or.inl rfl))
            ⟨1 - γ', γ', hden.le, hγ'0.le, sub_add_cancel 1 γ', rfl⟩
    rcases hx with hx_a | hx_b <;> rcases hy with hy_a | hy_b
    · exact Or.inl (convex_convexHull ℝ (insert a U) hx_a hy_a hr₁ hr₂ hrsum)
    · exact step hx_a hy_b hr₁ hr₂ hrsum
    · rw [add_comm (r₁ • x)]
      exact step hy_a hx_b hr₂ hr₁ (add_comm r₁ r₂ ▸ hrsum)
    · exact Or.inr (convex_convexHull ℝ (insert b U) hx_b hy_b hr₁ hr₂ hrsum)
  · rintro z (hza | hzb)
    · exact convexHull_mono (by rintro w (rfl | hw); exacts [Or.inr (Or.inl rfl), Or.inl hw]) hza
    · exact convexHull_mono (by rintro w (rfl | hw); exacts [Or.inr (Or.inr rfl), Or.inl hw]) hzb

private lemma cross_convexHull_inter_eq {d : ℕ}
    {π : AffineSubspace ℝ (EuclideanSpaceDim (d + 1))}
    {X : Set (EuclideanSpaceDim (d + 1))} {a b c : EuclideanSpaceDim (d + 1)}
    (hs : IsCrossSetup d π X a b c)
    {U₁ U₂ : Set (EuclideanSpaceDim (d + 1))} {A₁ A₂ : Set (EuclideanSpaceDim (d + 1))}
    (hU₁ : Convex ℝ U₁) (hU₂ : Convex ℝ U₂)
    (hU₁_π : U₁ ⊆ (π : Set _)) (hU₂_π : U₂ ⊆ (π : Set _))
    (hA₁ : A₁ ⊆ ({a, b} : Set _)) (hA₂ : A₂ ⊆ ({a, b} : Set _))
    (hc₁ : a ∈ A₁ → b ∈ A₁ → c ∈ U₁) (hc₂ : a ∈ A₂ → b ∈ A₂ → c ∈ U₂) :
    convexHull ℝ (U₁ ∪ A₁) ∩ convexHull ℝ (U₂ ∪ A₂) =
      convexHull ℝ ((U₁ ∩ U₂) ∪ (A₁ ∩ A₂)) := by
  obtain ⟨ℓ, t, ht0, ht1, htc, hcπ, hπ_iff, hℓa, hℓb⟩ := exists_cross_functional hs
  have hℓb_neg : ℓ (b - c) < 0 := by
    rw [hℓb]; exact neg_neg_of_pos (div_pos (sub_pos.mpr ht1) ht0)
  have hU₁_0 : ∀ u ∈ U₁, ℓ (u - c) = 0 := fun u hu ↦ (hπ_iff u).mp (hU₁_π hu)
  have hU₂_0 : ∀ u ∈ U₂, ℓ (u - c) = 0 := fun u hu ↦ (hπ_iff u).mp (hU₂_π hu)
  have hA_cases (A : Set (EuclideanSpaceDim (d + 1))) (hA : A ⊆ {a, b}) :
      A = ∅ ∨ A = {a} ∨ A = {b} ∨ A = {a, b} := by
    by_cases ha : a ∈ A <;> by_cases hb : b ∈ A
    · exact Or.inr (Or.inr (Or.inr (Subset.antisymm hA fun z hz ↦ by
        rcases hz with rfl | rfl <;> assumption)))
    · exact Or.inr (Or.inl (Subset.antisymm (fun z hz ↦ by
        rcases hA hz with rfl | rfl; exacts [rfl, absurd hz hb]) (singleton_subset_iff.mpr ha)))
    · exact Or.inr (Or.inr (Or.inl (Subset.antisymm (fun z hz ↦ by
        rcases hA hz with rfl | rfl; exacts [absurd hz ha, rfl]) (singleton_subset_iff.mpr hb))))
    · exact Or.inl (eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
        rcases hA hz with rfl | rfl <;> contradiction)
  -- Characterize membership by the sign of `ℓ (q - c)`
  have mem_char {U A : Set (EuclideanSpaceDim (d + 1))} (hU : Convex ℝ U)
      (hU0 : ∀ u ∈ U, ℓ (u - c) = 0) (hA : A ⊆ {a, b}) (hcU : a ∈ A → b ∈ A → c ∈ U)
      (q : EuclideanSpaceDim (d + 1)) :
      q ∈ convexHull ℝ (U ∪ A) ↔
        (ℓ (q - c) = 0 ∧ q ∈ U) ∨
        (a ∈ A ∧ (q = a ∨ ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ℓ (q - c) = s ∧
          (1 - s)⁻¹ • (q - s • a) ∈ U)) ∨
        (b ∈ A ∧ (q = b ∨ ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ℓ (q - c) = s * ℓ (b - c) ∧
          (1 - s)⁻¹ • (q - s • b) ∈ U)) := by
    have hab_ne : a ≠ b := fun h ↦ by subst h; linarith [hℓa, hℓb_neg]
    have cone_a : q ∈ convexHull ℝ (insert a U) ↔
        (ℓ (q - c) = 0 ∧ q ∈ U) ∨ q = a ∨
        ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ℓ (q - c) = s ∧ (1 - s)⁻¹ • (q - s • a) ∈ U := by
      simpa [hℓa] using cone_mem_iff_of_linear ℓ hU hU0 (by linarith : ℓ (a - c) ≠ 0) (q := q)
    have cone_b : q ∈ convexHull ℝ (insert b U) ↔
        (ℓ (q - c) = 0 ∧ q ∈ U) ∨ q = b ∨
        ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ℓ (q - c) = s * ℓ (b - c) ∧ (1 - s)⁻¹ • (q - s • b) ∈ U :=
      cone_mem_iff_of_linear ℓ hU hU0 hℓb_neg.ne (q := q)
    rcases hA_cases A hA with rfl | rfl | rfl | rfl
    · rw [union_empty, hU.convexHull_eq]
      exact ⟨fun hqU ↦ Or.inl ⟨hU0 q hqU, hqU⟩,
        by rintro (⟨_, hqU⟩ | ⟨ha, _⟩ | ⟨hb, _⟩)
           exacts [hqU, absurd ha (notMem_empty a), absurd hb (notMem_empty b)]⟩
    · rw [union_singleton, cone_a]
      exact ⟨by rintro (h0 | ha); exacts [Or.inl h0, Or.inr (Or.inl ⟨mem_singleton a, ha⟩)],
        by rintro (h0 | ⟨_, ha⟩ | ⟨hb, _⟩)
           exacts [Or.inl h0, Or.inr ha, absurd (mem_singleton_iff.mp hb) hab_ne.symm]⟩
    · rw [union_singleton, cone_b]
      exact ⟨by rintro (h0 | hb); exacts [Or.inl h0, Or.inr (Or.inr ⟨mem_singleton b, hb⟩)],
        by rintro (h0 | ⟨ha, _⟩ | ⟨_, hb⟩)
           exacts [Or.inl h0, absurd (mem_singleton_iff.mp ha) hab_ne, Or.inr hb]⟩
    · have ha_ab : a ∈ ({a, b} : Set _) := mem_insert a {b}
      have hb_ab : b ∈ ({a, b} : Set _) := mem_insert_of_mem a (mem_singleton b)
      rw [convexHull_insert_ab_eq_union_cones ht0 ht1 htc hU (hcU ha_ab hb_ab),
        mem_union, cone_a, cone_b]
      exact ⟨by rintro ((h0 | ha) | (h0 | hb))
                exacts [Or.inl h0, Or.inr (Or.inl ⟨ha_ab, ha⟩),
                  Or.inl h0, Or.inr (Or.inr ⟨hb_ab, hb⟩)],
             by rintro (h0 | ⟨_, ha⟩ | ⟨_, hb⟩)
                exacts [Or.inl (Or.inl h0), Or.inl (Or.inr ha), Or.inr (Or.inr hb)]⟩
  refine Subset.antisymm (fun q ⟨hq₁, hq₂⟩ ↦ ?_)
    (subset_inter
      (convexHull_mono (union_subset_union inter_subset_left inter_subset_left))
      (convexHull_mono (union_subset_union inter_subset_right inter_subset_right)))
  rw [mem_char hU₁ hU₁_0 hA₁ hc₁ q] at hq₁
  rw [mem_char hU₂ hU₂_0 hA₂ hc₂ q] at hq₂
  rw [mem_char (hU₁.inter hU₂) (fun u hu ↦ hU₁_0 u hu.1)
    (inter_subset_left.trans hA₁)
    (fun ha hb ↦ ⟨hc₁ ha.1 hb.1, hc₂ ha.2 hb.2⟩) q]
  -- Compare signs of `ℓ (q - c)` across the three mutually exclusive branches (`= 0`, `> 0`, `< 0`)
  have sign_a {P : ℝ → Prop}
      (h : q = a ∨ ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ℓ (q - c) = s ∧ P s) :
      0 < ℓ (q - c) := by
    rcases h with rfl | ⟨s, hs0, _, hq, _⟩ <;> linarith [hℓa]
  have sign_b {P : ℝ → Prop}
      (h : q = b ∨ ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ℓ (q - c) = s * ℓ (b - c) ∧ P s) :
      ℓ (q - c) < 0 := by
    rcases h with rfl | ⟨s, hs0, _, hq, _⟩
    · exact hℓb_neg
    · rw [hq]; exact mul_neg_of_pos_of_neg hs0 hℓb_neg
  rcases hq₁ with ⟨hq0, hqU₁⟩ | ⟨ha₁, hqa₁⟩ | ⟨hb₁, hqb₁⟩ <;>
    rcases hq₂ with ⟨_, hqU₂⟩ | ⟨ha₂, hqa₂⟩ | ⟨hb₂, hqb₂⟩
  · exact Or.inl ⟨hq0, hqU₁, hqU₂⟩
  · linarith [sign_a hqa₂]
  · linarith [sign_b hqb₂]
  · linarith [sign_a hqa₁]
  · refine Or.inr (Or.inl ⟨⟨ha₁, ha₂⟩, ?_⟩)
    rcases hqa₁ with rfl | ⟨s₁, hs₁0, hs₁1, hqs₁, hu₁⟩ <;>
      rcases hqa₂ with heq | ⟨s₂, hs₂0, hs₂1, hqs₂, hu₂⟩
    · exact Or.inl rfl
    · linarith [hℓa]
    · subst heq; linarith [hℓa]
    · have hs_eq : s₁ = s₂ := hqs₁.symm.trans hqs₂
      subst hs_eq
      exact Or.inr ⟨s₁, hs₁0, hs₁1, hqs₁, hu₁, hu₂⟩
  · linarith [sign_a hqa₁, sign_b hqb₂]
  · linarith [sign_b hqb₁]
  · linarith [sign_b hqb₁, sign_a hqa₂]
  · refine Or.inr (Or.inr ⟨⟨hb₁, hb₂⟩, ?_⟩)
    rcases hqb₁ with rfl | ⟨s₁, hs₁0, hs₁1, hqs₁, hu₁⟩ <;>
      rcases hqb₂ with heq | ⟨s₂, hs₂0, hs₂1, hqs₂, hu₂⟩
    · exact Or.inl rfl
    · nlinarith [hℓb_neg]
    · subst heq; nlinarith [hℓb_neg]
    · have hs_eq : s₁ = s₂ := mul_right_cancel₀ hℓb_neg.ne (hqs₁.symm.trans hqs₂)
      subst hs_eq
      exact Or.inr ⟨s₁, hs₁0, hs₁1, hqs₁, hu₁, hu₂⟩

/-- Well-definedness of the cross-operator: if $ab \cap \pi = \{c\} = a'b' \cap \pi$ for two pairs
of opposite-side points $(a, b)$ and $(a', b')$, then $X \cup \{a, b\} \equiv X \cup \{a', b'\}$
via $f(a) = a'$, $f(b) = b'$, and $f(x) = x$ for $x \in X$. -/
theorem crossConfig_equiv_of_same_inter {d : ℕ}
    {π : AffineSubspace ℝ (EuclideanSpaceDim (d + 1))}
    {X : Set (EuclideanSpaceDim (d + 1))} {a b a' b' c : EuclideanSpaceDim (d + 1)}
    (hs : IsCrossSetup d π X a b c) (hs' : IsCrossSetup d π X a' b' c) :
    ConfigEquiv (crossConfig X a b) (crossConfig X a' b') := by
  classical
  have mkX {p q z : EuclideanSpaceDim (d + 1)} (hz : z ∈ X) : z ∈ crossConfig X p q :=
    mem_crossConfig_iff.mpr (Or.inl hz)
  have mkL (p q : EuclideanSpaceDim (d + 1)) : p ∈ crossConfig X p q :=
    mem_crossConfig_iff.mpr (Or.inr (Or.inl rfl))
  have mkR (p q : EuclideanSpaceDim (d + 1)) : q ∈ crossConfig X p q :=
    mem_crossConfig_iff.mpr (Or.inr (Or.inr rfl))
  -- Characterize `rchOperator (crossConfig X a b)` purely in terms of `X` and `c`
  have rch_spec {p q : EuclideanSpaceDim (d + 1)} (hpq : IsCrossSetup d π X p q c) :
      p ∉ X ∧ q ∉ X ∧ p ≠ q ∧
        ∀ (S : Set (crossConfig X p q)),
          let S_X : Set (EuclideanSpaceDim (d + 1)) := (Subtype.val '' S) ∩ X
          let hpS : Prop := ⟨p, mkL p q⟩ ∈ S
          let hqS : Prop := ⟨q, mkR p q⟩ ∈ S
          (⟨p, mkL p q⟩ ∈ rchOperator (crossConfig X p q) S ↔ hpS) ∧
          (⟨q, mkR p q⟩ ∈ rchOperator (crossConfig X p q) S ↔ hqS) ∧
          ∀ x (hx : x ∈ X),
            ⟨x, mkX hx⟩ ∈ rchOperator (crossConfig X p q) S ↔
              (if hpS ∧ hqS then x ∈ convexHull ℝ (insert c S_X) else x ∈ convexHull ℝ S_X) := by
    obtain ⟨ℓ, t, ht0, ht1, htc, hcπ, hπ_iff, hℓp, hℓq⟩ := exists_cross_functional hpq
    have hℓq_neg : ℓ (q - c) < 0 := by
      rw [hℓq]; exact neg_neg_of_pos (div_pos (sub_pos.mpr ht1) ht0)
    have hp_notX : p ∉ X := fun hx ↦ hpq.opp_side.2.1 (hpq.subset_plane hx)
    have hq_notX : q ∉ X := fun hx ↦ hpq.opp_side.2.2 (hpq.subset_plane hx)
    have hpq_ne : p ≠ q := fun h ↦ by subst h; linarith
    refine ⟨hp_notX, hq_notX, hpq_ne, fun S ↦ ?_⟩
    intro S_X hpS hqS
    let U := convexHull ℝ S_X
    have hU_π : U ⊆ (π : Set _) :=
      convexHull_min (inter_subset_right.trans hpq.subset_plane) π.convex
    have hU0 : ∀ u ∈ U, ℓ (u - c) = 0 := fun u hu ↦ (hπ_iff u).mp (hU_π hu)
    let A : Set (EuclideanSpaceDim (d + 1)) := (Subtype.val '' S) ∩ {p, q}
    have hval_split : Subtype.val '' S = S_X ∪ A := by
      ext z; simp only [S_X, A, mem_union, mem_inter_iff, mem_image]
      constructor
      · rintro ⟨y, hyS, rfl⟩
        rcases mem_crossConfig_iff.mp y.2 with hyX | hyp | hyq
        · exact Or.inl ⟨⟨y, hyS, rfl⟩, hyX⟩
        · exact Or.inr ⟨⟨y, hyS, rfl⟩, Or.inl hyp⟩
        · exact Or.inr ⟨⟨y, hyS, rfl⟩, Or.inr hyq⟩
      · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
    have hch_eq : convexHull ℝ (Subtype.val '' S) = convexHull ℝ (U ∪ A) := by
      rw [hval_split]
      refine Subset.antisymm
        (convexHull_mono (union_subset_union_left A (subset_convexHull ℝ S_X)))
        (convexHull_min (union_subset
          (convexHull_mono subset_union_left)
          (subset_union_right.trans (subset_convexHull ℝ _))) (convex_convexHull ℝ _))
    let affL : EuclideanSpaceDim (d + 1) →ᵃ[ℝ] ℝ :=
      { toFun := fun z ↦ ℓ (z - c)
        linear := ℓ
        map_vadd' := fun z v ↦ by
          simp only [vadd_eq_add]
          rw [show v + z - c = v + (z - c) by abel, map_add] }
    refine ⟨⟨fun hm ↦ ?_, fun hm ↦ (rchOperator _).le_closure S hm⟩,
      ⟨fun hm ↦ ?_, fun hm ↦ (rchOperator _).le_closure S hm⟩, fun x hx ↦ ?_⟩
    · by_contra hnp
      rw [mem_rchOperator_iff] at hm
      have hle : Subtype.val '' S ⊆ {z | ℓ (z - c) ≤ 0} := by
        rintro _ ⟨y, hyS, rfl⟩
        change ℓ (y.1 - c) ≤ 0
        rcases mem_crossConfig_iff.mp y.2 with hyX | hyp | hyq
        · rw [(hπ_iff y.1).mp (hpq.subset_plane hyX)]
        · exact False.elim (hnp ((Subtype.ext hyp : y = ⟨p, mkL p q⟩) ▸ hyS : ⟨p, mkL p q⟩ ∈ S))
        · rw [hyq]; exact hℓq_neg.le
      have hconv_le : Convex ℝ {z | ℓ (z - c) ≤ 0} := (convex_Iic (0 : ℝ)).affine_preimage affL
      have hp_le : ℓ (p - c) ≤ 0 := convexHull_min hle hconv_le hm
      linarith
    · by_contra hnq
      rw [mem_rchOperator_iff] at hm
      have hge : Subtype.val '' S ⊆ {z | 0 ≤ ℓ (z - c)} := by
        rintro _ ⟨y, hyS, rfl⟩
        change 0 ≤ ℓ (y.1 - c)
        rcases mem_crossConfig_iff.mp y.2 with hyX | hyp | hyq
        · rw [(hπ_iff y.1).mp (hpq.subset_plane hyX)]
        · rw [hyp]; linarith
        · exact False.elim (hnq ((Subtype.ext hyq : y = ⟨q, mkR p q⟩) ▸ hyS : ⟨q, mkR p q⟩ ∈ S))
      have hconv_ge : Convex ℝ {z | 0 ≤ ℓ (z - c)} := (convex_Ici (0 : ℝ)).affine_preimage affL
      have hq_ge : 0 ≤ ℓ (q - c) := convexHull_min hge hconv_ge hm
      linarith
    · rw [mem_rchOperator_iff, hch_eq]
      dsimp only
      have hx0 : ℓ (x - c) = 0 := (hπ_iff x).mp (hpq.subset_plane hx)
      by_cases hpq_both : hpS ∧ hqS
      · simp only [hpq_both]
        have hA_pq : A = {p, q} := Subset.antisymm inter_subset_right fun z hz ↦ by
          rcases hz with hzp | hzq
          · subst z; exact ⟨⟨⟨p, mkL p q⟩, hpq_both.1, rfl⟩, Or.inl rfl⟩
          · subst z; exact ⟨⟨⟨q, mkR p q⟩, hpq_both.2, rfl⟩, Or.inr rfl⟩
        rw [hA_pq]
        let U' := convexHull ℝ (insert c S_X)
        have hU'_eq : convexHull ℝ (U ∪ {p, q}) = convexHull ℝ (U' ∪ {p, q}) := by
          have hc_pq : c ∈ convexHull ℝ ({p, q} : Set _) := by
            rw [convexHull_pair, htc]
            exact ⟨1 - t, t, (sub_pos.mpr ht1).le, ht0.le, sub_add_cancel 1 t, rfl⟩
          refine Subset.antisymm
            (convexHull_mono (union_subset_union_left _ (convexHull_mono (subset_insert c S_X))))
            (convexHull_min (union_subset
              (convexHull_min (insert_subset (convexHull_mono subset_union_right hc_pq)
                ((subset_convexHull ℝ S_X).trans
                  (subset_union_left.trans (subset_convexHull ℝ _)))) (convex_convexHull ℝ _))
              (subset_union_right.trans (subset_convexHull ℝ _))) (convex_convexHull ℝ _))
        have hU'_0 : ∀ u ∈ U', ℓ (u - c) = 0 := fun u hu ↦
          (hπ_iff u).mp (convexHull_min (insert_subset hcπ
            (inter_subset_right.trans hpq.subset_plane)) π.convex hu)
        rw [hU'_eq, convexHull_insert_ab_eq_union_cones ht0 ht1 htc (convex_convexHull ℝ _)
          (subset_convexHull ℝ _ (mem_insert c S_X)), mem_union,
          cone_mem_iff_of_linear ℓ (convex_convexHull ℝ _) hU'_0 (by linarith),
          cone_mem_iff_of_linear ℓ (convex_convexHull ℝ _) hU'_0 hℓq_neg.ne]
        constructor
        · rintro ((⟨_, hU'⟩ | heq | ⟨s, hs0, _, hxs, _⟩) |
            (⟨_, hU'⟩ | heq | ⟨s, hs0, _, hxs, _⟩))
          · exact hU'
          · rw [heq] at hx0; linarith
          · rw [hℓp, mul_one] at hxs; linarith
          · exact hU'
          · rw [heq] at hx0; linarith
          · nlinarith
        · intro hU'; exact Or.inl (Or.inl ⟨hx0, hU'⟩)
      · simp only [hpq_both]
        have hA_cases' : A = ∅ ∨ A = {p} ∨ A = {q} := by
          by_cases hpA : p ∈ A <;> by_cases hqA : q ∈ A
          · exfalso; apply hpq_both
            obtain ⟨⟨y₁, hy₁, hy₁_eq⟩, _⟩ := hpA
            obtain ⟨⟨y₂, hy₂, hy₂_eq⟩, _⟩ := hqA
            exact ⟨((Subtype.ext hy₁_eq : y₁ = ⟨p, mkL p q⟩) ▸ hy₁ : ⟨p, mkL p q⟩ ∈ S),
              ((Subtype.ext hy₂_eq : y₂ = ⟨q, mkR p q⟩) ▸ hy₂ : ⟨q, mkR p q⟩ ∈ S)⟩
          · exact Or.inr (Or.inl (Subset.antisymm (fun z hz ↦ by
              rcases hz.2 with rfl | rfl; exacts [rfl, absurd hz hqA])
              (singleton_subset_iff.mpr hpA)))
          · exact Or.inr (Or.inr (Subset.antisymm (fun z hz ↦ by
              rcases hz.2 with rfl | rfl; exacts [absurd hz hpA, rfl])
              (singleton_subset_iff.mpr hqA)))
          · exact Or.inl (eq_empty_iff_forall_notMem.mpr fun z hz ↦ by
              rcases hz.2 with rfl | rfl <;> contradiction)
        rcases hA_cases' with hA0 | hAp | hAq
        · rw [hA0, union_empty, (convex_convexHull ℝ S_X).convexHull_eq]
          exact Iff.rfl
        · rw [hAp, union_singleton,
            cone_mem_iff_of_linear ℓ (convex_convexHull ℝ _) hU0 (by linarith)]
          exact ⟨fun h ↦ by
            rcases h with ⟨_, hU⟩ | heq | ⟨s, hs0, _, hxs, _⟩
            · exact hU
            · rw [heq] at hx0; linarith
            · rw [hℓp, mul_one] at hxs; linarith, fun hU ↦ Or.inl ⟨hx0, hU⟩⟩
        · rw [hAq, union_singleton,
            cone_mem_iff_of_linear ℓ (convex_convexHull ℝ _) hU0 hℓq_neg.ne]
          exact ⟨fun h ↦ by
            rcases h with ⟨_, hU⟩ | heq | ⟨s, hs0, _, hxs, _⟩
            · exact hU
            · rw [heq] at hx0; linarith
            · nlinarith, fun hU ↦ Or.inl ⟨hx0, hU⟩⟩
  obtain ⟨ha_notX, hb_notX, hab_ne, hrch⟩ := rch_spec hs
  obtain ⟨ha'_notX, hb'_notX, ha'b'_ne, hrch'⟩ := rch_spec hs'
  let toF (z : crossConfig X a b) : crossConfig X a' b' :=
    if hz : z.1 ∈ X then ⟨z.1, mkX hz⟩
    else if z.1 = a then ⟨a', mkL a' b'⟩
    else ⟨b', mkR a' b'⟩
  let invF (w : crossConfig X a' b') : crossConfig X a b :=
    if hw : w.1 ∈ X then ⟨w.1, mkX hw⟩
    else if w.1 = a' then ⟨a, mkL a b⟩
    else ⟨b, mkR a b⟩
  have hleft : Function.LeftInverse invF toF := fun ⟨z, hz⟩ ↦ by
    rcases mem_crossConfig_iff.mp hz with hzX | rfl | rfl
    · simp [toF, invF, hzX]
    · simp [toF, invF, ha_notX, ha'_notX]
    · simp [toF, invF, hb_notX, hb'_notX, hab_ne.symm, ha'b'_ne.symm]
  have hright : Function.RightInverse invF toF := fun ⟨w, hw⟩ ↦ by
    rcases mem_crossConfig_iff.mp hw with hwX | rfl | rfl
    · simp [toF, invF, hwX]
    · simp [toF, invF, ha_notX, ha'_notX]
    · simp [toF, invF, hb_notX, hb'_notX, hab_ne.symm, ha'b'_ne.symm]
  let eqv : crossConfig X a b ≃ crossConfig X a' b' :=
    { toFun := toF, invFun := invF, left_inv := hleft, right_inv := hright }
  refine configEquiv_def.mpr ⟨{ toEquiv := eqv, map_rchOperator' := fun S ↦ ?_ }⟩
  ext ⟨w, hw⟩
  have heqv_X (x : EuclideanSpaceDim (d + 1)) (hx : x ∈ X) :
      eqv ⟨x, mkX hx⟩ = ⟨x, mkX hx⟩ := by simp [eqv, toF, hx]
  have heqv_a : eqv ⟨a, mkL a b⟩ = ⟨a', mkL a' b'⟩ := by
    simp [eqv, toF, ha_notX]
  have heqv_b : eqv ⟨b, mkR a b⟩ = ⟨b', mkR a' b'⟩ := by
    simp [eqv, toF, hb_notX, hab_ne.symm]
  have hSX_eq : (Subtype.val '' (eqv '' S)) ∩ X = (Subtype.val '' S) ∩ X := by
    ext x; simp only [mem_inter_iff, mem_image]
    constructor
    · rintro ⟨⟨_, ⟨z, hzS, rfl⟩, hzx⟩, hxX⟩
      refine ⟨⟨⟨x, mkX hxX⟩, ?_, rfl⟩, hxX⟩
      have hz_eq : z = ⟨x, mkX hxX⟩ := eqv.injective (by rw [heqv_X x hxX]; exact Subtype.ext hzx)
      exact hz_eq ▸ hzS
    · rintro ⟨⟨z, hzS, rfl⟩, hxX⟩
      have hz_eq : z = ⟨z.1, mkX hxX⟩ := rfl
      exact ⟨⟨eqv z, ⟨z, hzS, rfl⟩, by rw [hz_eq, heqv_X z.1 hxX]⟩, hxX⟩
  have ha_iff : (⟨a', mkL a' b'⟩ ∈ eqv '' S) ↔ ⟨a, mkL a b⟩ ∈ S := by
    rw [← heqv_a, eqv.injective.mem_set_image]
  have hb_iff : (⟨b', mkR a' b'⟩ ∈ eqv '' S) ↔ ⟨b, mkR a b⟩ ∈ S := by
    rw [← heqv_b, eqv.injective.mem_set_image]
  rcases mem_crossConfig_iff.mp hw with hwX | hwa' | hwb'
  · have hlhs : (⟨w, mkX hwX⟩ ∈ eqv '' rchOperator (crossConfig X a b) S) ↔
        ⟨w, mkX hwX⟩ ∈ rchOperator (crossConfig X a b) S := by
      conv_lhs => rw [← heqv_X w hwX]
      exact eqv.injective.mem_set_image
    rw [hlhs, (hrch S).2.2 w hwX, (hrch' (eqv '' S)).2.2 w hwX, hSX_eq, ha_iff, hb_iff]
  · subst w
    have hlhs : (⟨a', mkL a' b'⟩ ∈ eqv '' rchOperator (crossConfig X a b) S) ↔
        ⟨a, mkL a b⟩ ∈ rchOperator (crossConfig X a b) S := by
      rw [← heqv_a, eqv.injective.mem_set_image]
    rw [hlhs, (hrch S).1, (hrch' (eqv '' S)).1, ha_iff]
  · subst w
    have hlhs : (⟨b', mkR a' b'⟩ ∈ eqv '' rchOperator (crossConfig X a b) S) ↔
        ⟨b, mkR a b⟩ ∈ rchOperator (crossConfig X a b) S := by
      rw [← heqv_b, eqv.injective.mem_set_image]
    rw [hlhs, (hrch S).2.1, (hrch' (eqv '' S)).2.1, hb_iff]

/-- Every element of $\mathscr{K}^{d+1}(X * c)$ has the form $\mathrm{ch}(Z \cup A)$ for some
$Z \in \mathscr{K}^d(X)$ and $A \subseteq \{a, b\}$ whenever $c \in \overline{X}$. -/
theorem crossConfig_mem_chLattice_decomp_of_mem_completion {d : ℕ}
    {π : AffineSubspace ℝ (EuclideanSpaceDim (d + 1))}
    {X : Set (EuclideanSpaceDim (d + 1))} {a b c : EuclideanSpaceDim (d + 1)}
    (hs : IsCrossSetup d π X a b c) (hc : c ∈ configCompletion X)
    {W : ConvexLattice (EuclideanSpaceDim (d + 1))}
    (hW : W ∈ chLattice (crossConfig X a b)) :
    ∃ Z ∈ chLattice X, ∃ (ba bb : Bool),
      W = mkConvex
        (convexHull ℝ ((Z : Set _) ∪ ((if ba then {a} else ∅) ∪ (if bb then {b} else ∅))))
        (convex_convexHull ℝ _) := by
  classical
  have hc_ch : singletonConvex c ∈ chLattice X := mem_configCompletion_iff.mp hc
  have hZ_π {Z : ConvexLattice (EuclideanSpaceDim (d + 1))} (hZ : Z ∈ chLattice X) :
      (Z : Set (EuclideanSpaceDim (d + 1))) ⊆ (π : Set (EuclideanSpaceDim (d + 1))) := by
    refine chLattice_induction
      (P := fun B ↦ (B : Set (EuclideanSpaceDim (d + 1))) ⊆ (π : Set (EuclideanSpaceDim (d + 1))))
      ?_ ?_ ?_ ?_ hZ
    · simp
    · intro x hx; rw [coe_singletonConvex, singleton_subset_iff]; exact hs.subset_plane hx
    · intro B₁ B₂ _ _ ih₁ ih₂
      rw [coe_sup_convex]; exact convexHull_min (union_subset ih₁ ih₂) π.convex
    · intro B₁ B₂ _ _ ih₁ ih₂
      rw [coe_inf_convex]; exact inter_subset_left.trans ih₁
  let setAB (ba bb : Bool) : Set (EuclideanSpaceDim (d + 1)) :=
    (if ba then {a} else ∅) ∪ (if bb then {b} else ∅)
  have hsetAB_sub (ba bb : Bool) : setAB ba bb ⊆ {a, b} := by
    cases ba <;> cases bb <;> intro z hz <;> simp [setAB] at hz ⊢ <;> tauto
  let adj (Z : ConvexLattice (EuclideanSpaceDim (d + 1))) (ba bb : Bool) :
      ConvexLattice (EuclideanSpaceDim (d + 1)) :=
    if ba = true ∧ bb = true then Z ⊔ singletonConvex c else Z
  have hadj_mem {Z} (hZ : Z ∈ chLattice X) (ba bb : Bool) : adj Z ba bb ∈ chLattice X := by
    dsimp [adj]; split_ifs; exacts [sup_mem_chLattice hZ hc_ch, hZ]
  have hadj_hull (Z : ConvexLattice (EuclideanSpaceDim (d + 1))) (ba bb : Bool) :
      convexHull ℝ ((adj Z ba bb : Set _) ∪ setAB ba bb) =
        convexHull ℝ ((Z : Set _) ∪ setAB ba bb) := by
    dsimp [adj]
    split_ifs with hboth
    · rcases hboth with ⟨rfl, rfl⟩
      have hab_set : setAB true true = {a, b} := by ext z; simp [setAB, or_comm]
      have hc_ab : c ∈ convexHull ℝ (setAB true true) := by
        rw [hab_set, convexHull_pair]
        exact hs.mem_both.1
      rw [coe_sup_convex, coe_singletonConvex]
      refine Subset.antisymm
        (convexHull_min (union_subset
          (convexHull_min (union_subset
            (subset_union_left.trans (subset_convexHull ℝ _))
            (singleton_subset_iff.mpr (convexHull_mono subset_union_right hc_ab)))
            (convex_convexHull ℝ _))
          (subset_union_right.trans (subset_convexHull ℝ _))) (convex_convexHull ℝ _))
        (convexHull_mono (union_subset_union_left _
          (subset_union_left.trans (subset_convexHull ℝ _))))
    · rfl
  let P (B : ConvexLattice (EuclideanSpaceDim (d + 1))) : Prop :=
    ∃ Z ∈ chLattice X, ∃ ba bb : Bool,
      B = mkConvex (convexHull ℝ ((Z : Set _) ∪ setAB ba bb)) (convex_convexHull ℝ _)
  refine chLattice_induction (P := P) ?_ ?_ ?_ ?_ hW
  · refine ⟨⊥, bot_mem_chLattice X, false, false, ?_⟩
    apply SetLike.coe_injective; simp [setAB]
  · intro x hx
    rcases mem_crossConfig_iff.mp hx with hxX | rfl | rfl
    · refine ⟨singletonConvex x, singleton_mem_chLattice hxX, false, false, ?_⟩
      apply SetLike.coe_injective; simp [setAB]
    · refine ⟨⊥, bot_mem_chLattice X, true, false, ?_⟩
      apply SetLike.coe_injective; simp [setAB]
    · refine ⟨⊥, bot_mem_chLattice X, false, true, ?_⟩
      apply SetLike.coe_injective; simp [setAB]
  · rintro B₁ B₂ _ _ ⟨Z₁, hZ₁, ba₁, bb₁, rfl⟩ ⟨Z₂, hZ₂, ba₂, bb₂, rfl⟩
    refine ⟨Z₁ ⊔ Z₂, sup_mem_chLattice hZ₁ hZ₂, ba₁ || ba₂, bb₁ || bb₂, ?_⟩
    apply SetLike.coe_injective
    rw [coe_sup_convex, coe_mkConvex, coe_mkConvex, coe_mkConvex, coe_sup_convex]
    have hunion : setAB ba₁ bb₁ ∪ setAB ba₂ bb₂ = setAB (ba₁ || ba₂) (bb₁ || bb₂) := by
      cases ba₁ <;> cases ba₂ <;> cases bb₁ <;> cases bb₂ <;> ext z <;> simp [setAB]; tauto
    refine Subset.antisymm
      (convexHull_min (union_subset
        (convexHull_mono (union_subset
          (subset_union_left.trans ((subset_convexHull ℝ _).trans subset_union_left))
          (by rw [← hunion]; exact subset_union_left.trans subset_union_right)))
        (convexHull_mono (union_subset
          (subset_union_right.trans ((subset_convexHull ℝ _).trans subset_union_left))
          (by rw [← hunion]; exact subset_union_right.trans subset_union_right))))
        (convex_convexHull ℝ _))
      (convexHull_min (union_subset
        (convexHull_min (union_subset
          ((subset_union_left.trans (subset_convexHull ℝ _)).trans
            (subset_union_left.trans (subset_convexHull ℝ _)))
          ((subset_union_left.trans (subset_convexHull ℝ _)).trans
            (subset_union_right.trans (subset_convexHull ℝ _))))
          (convex_convexHull ℝ _))
        (by
          rw [← hunion]
          exact union_subset
            ((subset_union_right.trans (subset_convexHull ℝ _)).trans
              (subset_union_left.trans (subset_convexHull ℝ _)))
            ((subset_union_right.trans (subset_convexHull ℝ _)).trans
              (subset_union_right.trans (subset_convexHull ℝ _)))))
        (convex_convexHull ℝ _))
  · rintro B₁ B₂ _ _ ⟨Z₁, hZ₁, ba₁, bb₁, rfl⟩ ⟨Z₂, hZ₂, ba₂, bb₂, rfl⟩
    let U₁ := adj Z₁ ba₁ bb₁
    let U₂ := adj Z₂ ba₂ bb₂
    have hU₁_mem : U₁ ∈ chLattice X := hadj_mem hZ₁ ba₁ bb₁
    have hU₂_mem : U₂ ∈ chLattice X := hadj_mem hZ₂ ba₂ bb₂
    obtain ⟨ℓ, t, ht0, ht1, _, _, _, hℓa, hℓb⟩ := exists_cross_functional hs
    have hab_ne : a ≠ b := fun h ↦ by
      subst h
      have : ℓ (a - c) < 0 := by
        rw [hℓb]; exact neg_neg_of_pos (div_pos (sub_pos.mpr ht1) ht0)
      linarith
    have hinter_AB : setAB ba₁ bb₁ ∩ setAB ba₂ bb₂ = setAB (ba₁ && ba₂) (bb₁ && bb₂) := by
      cases ba₁ <;> cases ba₂ <;> cases bb₁ <;> cases bb₂ <;>
        ext z <;> simp [setAB, hab_ne, hab_ne.symm]
    have hc_imp (Z : ConvexLattice _) (ba bb : Bool) :
        a ∈ setAB ba bb → b ∈ setAB ba bb → c ∈ (adj Z ba bb : Set _) := by
      intro ha hb
      have hba : ba = true := by cases ba <;> simp [setAB, hab_ne] at ha ⊢
      have hbb : bb = true := by cases bb <;> simp [setAB, hab_ne.symm] at hb ⊢
      dsimp [adj]
      simp only [hba, hbb, and_self, ↓reduceIte, coe_sup_convex, coe_singletonConvex]
      exact subset_convexHull ℝ _ (Or.inr (mem_singleton c))
    refine ⟨U₁ ⊓ U₂, inf_mem_chLattice hU₁_mem hU₂_mem, ba₁ && ba₂, bb₁ && bb₂, ?_⟩
    apply SetLike.coe_injective
    rw [coe_inf_convex, coe_mkConvex, coe_mkConvex, coe_mkConvex, coe_inf_convex,
      ← hadj_hull Z₁ ba₁ bb₁, ← hadj_hull Z₂ ba₂ bb₂, ← hinter_AB]
    exact cross_convexHull_inter_eq hs (convex_coe U₁) (convex_coe U₂)
      (hZ_π hU₁_mem) (hZ_π hU₂_mem) (hsetAB_sub ba₁ bb₁) (hsetAB_sub ba₂ bb₂)
      (hc_imp Z₁ ba₁ bb₁) (hc_imp Z₂ ba₂ bb₂)

/-- Sharp cardinality bound $|\mathscr{K}^{d+1}(X * c)| \le 4 |\mathscr{K}^d(X)|$ when
$c \in \overline{X}$ and $\mathscr{K}^d(X)$ is finite. -/
theorem crossConfig_chLattice_ncard_le_of_mem_completion {d : ℕ}
    {π : AffineSubspace ℝ (EuclideanSpaceDim (d + 1))}
    {X : Set (EuclideanSpaceDim (d + 1))} {a b c : EuclideanSpaceDim (d + 1)}
    (hs : IsCrossSetup d π X a b c) (hc : c ∈ configCompletion X)
    (hfin : (chLattice X : Set (ConvexLattice (EuclideanSpaceDim (d + 1)))).Finite) :
    (chLattice (crossConfig X a b) : Set (ConvexLattice (EuclideanSpaceDim (d + 1)))).ncard ≤
      4 * (chLattice X : Set (ConvexLattice (EuclideanSpaceDim (d + 1)))).ncard := by
  have : Finite (chLattice X) := hfin.to_subtype
  let φ : Bool × Bool × chLattice X → ConvexLattice (EuclideanSpaceDim (d + 1)) :=
    fun ⟨ba, bb, Z⟩ ↦ mkConvex
      (convexHull ℝ ((Z.1 : Set _) ∪ ((if ba then {a} else ∅) ∪ (if bb then {b} else ∅))))
      (convex_convexHull ℝ _)
  have hsub :
      (chLattice (crossConfig X a b) : Set (ConvexLattice (EuclideanSpaceDim (d + 1)))) ⊆
        φ '' univ := fun W hW ↦ by
    obtain ⟨Z, hZ, ba, bb, rfl⟩ := crossConfig_mem_chLattice_decomp_of_mem_completion hs hc hW
    exact ⟨(ba, bb, ⟨Z, hZ⟩), mem_univ _, rfl⟩
  calc (chLattice (crossConfig X a b) : Set (ConvexLattice (EuclideanSpaceDim (d + 1)))).ncard
      ≤ (φ '' univ).ncard := Set.ncard_le_ncard hsub ((Set.toFinite univ).image φ)
    _ ≤ (univ : Set (Bool × Bool × chLattice X)).ncard := Set.ncard_image_le (Set.toFinite univ)
    _ = Nat.card (Bool × Bool × chLattice X) := Set.ncard_univ _
    _ = 4 * (chLattice X : Set (ConvexLattice (EuclideanSpaceDim (d + 1)))).ncard := by
        rw [Nat.card_prod, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
        have hcard_eq : Nat.card (chLattice X) =
            (chLattice X : Set (ConvexLattice (EuclideanSpaceDim (d + 1)))).ncard := rfl
        rw [hcard_eq]; ring

/-- When $c \in \overline{X}$ (in particular when $c \in X$), $\mathscr{K}^d(X)$ is finite if and
only if $\mathscr{K}^{d+1}(X * c)$ is finite. -/
theorem chLattice_crossConfig_finite_iff_of_mem_completion {d : ℕ}
    {π : AffineSubspace ℝ (EuclideanSpaceDim (d + 1))}
    {X : Set (EuclideanSpaceDim (d + 1))} {a b c : EuclideanSpaceDim (d + 1)}
    (hs : IsCrossSetup d π X a b c) (hc : c ∈ configCompletion X) :
    Finite (chLattice X) ↔ Finite (chLattice (crossConfig X a b)) := by
  constructor
  · intro hfin
    let φ : Bool × Bool × chLattice X → ConvexLattice (EuclideanSpaceDim (d + 1)) :=
      fun ⟨ba, bb, Z⟩ ↦ mkConvex
        (convexHull ℝ ((Z.1 : Set _) ∪ ((if ba then {a} else ∅) ∪ (if bb then {b} else ∅))))
        (convex_convexHull ℝ _)
    have hsub :
        (chLattice (crossConfig X a b) : Set (ConvexLattice (EuclideanSpaceDim (d + 1)))) ⊆
          range φ := fun W hW ↦ by
      obtain ⟨Z, hZ, ba, bb, rfl⟩ := crossConfig_mem_chLattice_decomp_of_mem_completion hs hc hW
      exact ⟨(ba, bb, ⟨Z, hZ⟩), rfl⟩
    exact ((Set.finite_range φ).subset hsub).to_subtype
  · intro hfin
    have hfin_set :
        (chLattice (crossConfig X a b) : Set (ConvexLattice (EuclideanSpaceDim (d + 1)))).Finite :=
      Set.toFinite _
    exact (hfin_set.subset
      (chLattice_mono (by rw [crossConfig_def]; exact subset_union_left))).to_subtype

/-- General sufficient condition for arbitrary $c \in \pi$: if $\mathscr{K}^d(X \cup \{c\})$ is
finite, then $\mathscr{K}^{d+1}(X * c)$ is finite. -/
theorem chLattice_crossConfig_finite_of_insert_finite {d : ℕ}
    {π : AffineSubspace ℝ (EuclideanSpaceDim (d + 1))}
    {X : Set (EuclideanSpaceDim (d + 1))} {a b c : EuclideanSpaceDim (d + 1)}
    (hs : IsCrossSetup d π X a b c) (hfin : Finite (chLattice (insert c X))) :
    Finite (chLattice (crossConfig X a b)) := by
  have hcπ : c ∈ (π : Set (EuclideanSpaceDim (d + 1))) := hs.mem_both.2
  have hs' : IsCrossSetup d π (insert c X) a b c :=
    ⟨hs.nonempty_plane, hs.finrank_plane, insert_subset hcπ hs.subset_plane, hs.opp_side,
      hs.inter_eq⟩
  have hfin_ins : Finite (chLattice (crossConfig (insert c X) a b)) :=
    (chLattice_crossConfig_finite_iff_of_mem_completion hs'
      (subset_configCompletion (insert c X) (mem_insert c X))).mp hfin
  have hfin_set :
      (chLattice (crossConfig (insert c X) a b) :
        Set (ConvexLattice (EuclideanSpaceDim (d + 1)))).Finite := Set.toFinite _
  exact (hfin_set.subset (chLattice_mono (by
    rw [crossConfig_def, crossConfig_def]
    exact union_subset_union_left _ (subset_insert c X)))).to_subtype

/-- In dimension $d = 1$ (collinear base $X \subseteq \pi$ in the plane), $\mathscr{K}^1(X)$ is
unconditionally finite if and only if $\mathscr{K}^2(X * c)$ is finite, for every $c \in \pi$. -/
theorem chLattice_crossConfig_dim_one_finite_iff
    {π : AffineSubspace ℝ (EuclideanSpaceDim (1 + 1))}
    {X : Set (EuclideanSpaceDim (1 + 1))} {a b c : EuclideanSpaceDim (1 + 1)}
    (hs : IsCrossSetup 1 π X a b c) :
    Finite (chLattice X) ↔ Finite (chLattice (crossConfig X a b)) := by
  refine ⟨fun hfin ↦ ?_, fun hfin ↦ ?_⟩
  · have hX_fin : X.Finite := finite_of_finite_chLattice hfin
    have hins_fin : (insert c X).Finite := hX_fin.insert c
    have hcπ : c ∈ (π : Set (EuclideanSpaceDim (1 + 1))) := hs.mem_both.2
    have hcol_π : Collinear ℝ (insert c X) := by
      have hsub : insert c X ⊆ (π : Set (EuclideanSpaceDim (1 + 1))) :=
        insert_subset hcπ hs.subset_plane
      have hle : vectorSpan ℝ (insert c X) ≤ π.direction :=
        Submodule.span_le.mpr (by
          rintro _ ⟨u, hu, v, hv, rfl⟩
          exact AffineSubspace.vsub_mem_direction (hsub hu) (hsub hv))
      exact collinear_iff_finrank_le_one.mpr
        ((Submodule.finrank_mono hle).trans hs.finrank_plane.le)
    have hlin : IsLinearConfig (insert c X).ncard (insert c X) :=
      isLinearConfig_iff.mpr ⟨(Set.ncard_pos hins_fin).mpr ⟨c, mem_insert c X⟩, hins_fin, rfl,
        hcol_π⟩
    exact chLattice_crossConfig_finite_of_insert_finite hs hlin.finite_chLattice.to_subtype
  · have hfin_set :
        (chLattice (crossConfig X a b) : Set (ConvexLattice (EuclideanSpaceDim (1 + 1)))).Finite :=
      Set.toFinite _
    exact (hfin_set.subset
      (chLattice_mono (by rw [crossConfig_def]; exact subset_union_left))).to_subtype

end CrossOperator

end Papers.arxiv_2407_17210
