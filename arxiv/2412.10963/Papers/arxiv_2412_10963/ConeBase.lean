module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Papers.arxiv_2412_10963.MonoidAndVertexUnion
public import PaperLib.AlgebraicTopology.SimplicialObject.Decalage
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.StdSimplex

/-!
# Cone Construction and Simplicial Identities

Formalizes the cone construction $CX = \Delta^0 \star X$ via
`SSet.join Δ[0] X`, the base inclusion $i \colon X \hookrightarrow CX$, join-cell simplices
$(c_k, x)$, cone-pair simplices $(c, x)$, and their face, degeneracy, and functorial identities
from Section 4.2 of `arXiv:2412.10963v1`.

## Main declarations

- `Papers.arxiv_2412_10963.coneSSet`, `Papers.arxiv_2412_10963.coneIncl`,
  `Papers.arxiv_2412_10963.coneMap`, `Papers.arxiv_2412_10963.coneFunctor`: cone
  construction, monomorphism $i \colon X \hookrightarrow CX$, and functoriality.
- `Papers.arxiv_2412_10963.coneVertex`, `Papers.arxiv_2412_10963.coneDegenerateVertex`,
  `Papers.arxiv_2412_10963.coneCellSimplex`, `Papers.arxiv_2412_10963.conePairSimplex`,
  `Papers.arxiv_2412_10963.conePairMap`: explicit cell simplices, face/degeneracy maps, and
  canonical map $X \to \mathrm{Dec}^0(CX)$.

## Source correspondence

- Section 4.2 of
  `main.tex` (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10963

open CategoryTheory Simplicial Opposite


private lemma opp_simplex_cases {P : SimplexCategoryᵒᵖ → Prop}
    (h : ∀ n : ℕ, P (op ⦋n⦌)) (q : SimplexCategoryᵒᵖ) : P q := by
  induction q using Opposite.rec with
  | op q => induction q using SimplexCategory.rec with | _ n => exact h n

private lemma simplexHom_ext {m n : ℕ} {f g : ⦋m⦌ ⟶ ⦋n⦌}
    (h : ∀ u : Fin (m + 1), (f.toOrderHom u : ℕ) = (g.toOrderHom u : ℕ)) : f = g :=
  SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun u ↦ Fin.ext (h u)))

/-! ### 4. Cone Construction $CX$, Simplicial Identities, and Connectedness / Finiteness -/

/-- Cone of a simplicial set $X$, defined via the `TauCeti` simplicial join
$CX = \Delta^0 \star X$. -/
abbrev coneSSet (X : SSet.{0}) : SSet.{0} := SSet.join (Δ[0] : SSet.{0}) X

theorem coneSSet_def (X : SSet.{0}) : coneSSet X = SSet.join (Δ[0] : SSet.{0}) X := rfl

/-- Canonical base inclusion $i \colon X \hookrightarrow CX$ into the cone over $X$. -/
@[expose] def coneIncl (X : SSet.{0}) : X ⟶ coneSSet X := SSet.join.inr (Δ[0] : SSet.{0}) X

theorem coneIncl_def (X : SSet.{0}) : coneIncl X = SSet.join.inr (Δ[0] : SSet.{0}) X := rfl

/-- The inclusion $i \colon X \hookrightarrow CX$ is a monomorphism. -/
instance instMonoConeIncl (X : SSet.{0}) : Mono (coneIncl X) := by
  rw [coneIncl_def, ← SSet.join.joinFiberOneIso_inv_ι]; exact mono_comp _ _

/-- Functorial action $Cf \colon CX \to CY$ on cones induced by $f \colon X \to Y$. -/
@[expose] def coneMap {X Y : SSet.{0}} (f : X ⟶ Y) : coneSSet X ⟶ coneSSet Y :=
  SSet.join.map (𝟙 _) f

theorem coneMap_def {X Y : SSet.{0}} (f : X ⟶ Y) : coneMap f = SSet.join.map (𝟙 _) f := rfl
@[simp] theorem coneMap_id (X : SSet.{0}) : coneMap (𝟙 X) = 𝟙 (coneSSet X) := SSet.join.map_id
@[reassoc] theorem coneMap_comp {X Y Z : SSet.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    coneMap (f ≫ g) = coneMap f ≫ coneMap g := by
  rw [coneMap_def, coneMap_def, coneMap_def, ← SSet.join.map_comp, Category.id_comp]
@[reassoc (attr := simp)] theorem coneIncl_comp_coneMap {X Y : SSet.{0}} (f : X ⟶ Y) :
    coneIncl X ≫ coneMap f = f ≫ coneIncl Y := SSet.join.inr_map (𝟙 _) f

/-- The cone construction as an endofunctor $C \colon \mathbf{sSet} \to \mathbf{sSet}$. -/
def coneFunctor : SSet.{0} ⥤ SSet.{0} where
  obj := coneSSet; map := coneMap; map_id := coneMap_id; map_comp := coneMap_comp

lemma stdSimplex_zero_eq {n : ℕ} (a b : (Δ[0] : SSet.{0}) _⦋n⦌) : a = b :=
  SSet.stdSimplex.ext _ _ fun i ↦ (Fin.eq_zero (a i)).trans (Fin.eq_zero (b i)).symm

/-- The cone point $c \in (CX)_0$. -/
@[expose]
def coneVertex (X : SSet.{0}) : (coneSSet X) _⦋0⦌ :=
  (SSet.join.inl (Δ[0] : SSet.{0}) X).app (op ⦋0⦌) (SSet.stdSimplex.const 0 0 (op ⦋0⦌))

/-- The $n$-fold degenerate cone-point simplex $c_n = (s_0)^n(c) \in (CX)_n$. -/
@[expose]
def coneDegenerateVertex (X : SSet.{0}) (n : ℕ) : (coneSSet X) _⦋n⦌ :=
  (SSet.join.inl (Δ[0] : SSet.{0}) X).app (op ⦋n⦌) (SSet.stdSimplex.const 0 0 (op ⦋n⦌))

theorem coneDegenerateVertex_def (X : SSet.{0}) (n : ℕ) :
    coneDegenerateVertex X n =
      (SSet.join.inl (Δ[0] : SSet.{0}) X).app (op ⦋n⦌) (SSet.stdSimplex.const 0 0 (op ⦋n⦌)) := by
  rfl

@[simp] theorem coneDegenerateVertex_zero (X : SSet.{0}) :
    coneDegenerateVertex X 0 = coneVertex X := by rfl

@[simp] theorem coneDegenerateVertex_map (X : SSet.{0}) {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    (coneSSet X).map θ.op (coneDegenerateVertex X n) = coneDegenerateVertex X m := by
  dsimp only [coneDegenerateVertex]; rw [← NatTrans.naturality_apply]
  exact congrArg ((SSet.join.inl (Δ[0] : SSet.{0}) X).app (op ⦋m⦌)) (stdSimplex_zero_eq _ _)

@[simp] theorem coneDegenerateVertex_δ (X : SSet.{0}) {n : ℕ} (i : Fin (n + 2)) :
    (coneSSet X).δ i (coneDegenerateVertex X (n + 1)) = coneDegenerateVertex X n :=
  coneDegenerateVertex_map X (SimplexCategory.δ i)
@[simp] theorem coneDegenerateVertex_σ (X : SSet.{0}) {n : ℕ} (j : Fin (n + 1)) :
    (coneSSet X).σ j (coneDegenerateVertex X n) = coneDegenerateVertex X (n + 1) :=
  coneDegenerateVertex_map X (SimplexCategory.σ j)

@[simp] theorem coneMap_coneDegenerateVertex {X Y : SSet.{0}} (f : X ⟶ Y) (n : ℕ) :
    (coneMap f).app (op ⦋n⦌) (coneDegenerateVertex X n) = coneDegenerateVertex Y n :=
  (ConcreteCategory.congr_hom
    (NatTrans.congr_app (SSet.join.inl_map (𝟙 (Δ[0] : SSet.{0})) f) (op ⦋n⦌))
    (SSet.stdSimplex.const 0 0 (op ⦋n⦌))).trans (by simp [coneDegenerateVertex])

@[simp] theorem coneMap_coneVertex {X Y : SSet.{0}} (f : X ⟶ Y) :
    (coneMap f).app (op ⦋0⦌) (coneVertex X) = coneVertex Y := coneMap_coneDegenerateVertex f 0
@[simp] theorem coneIncl_δ {X : SSet.{0}} {n : ℕ} (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    (coneSSet X).δ i ((coneIncl X).app (op ⦋n + 1⦌) x) = (coneIncl X).app (op ⦋n⦌) (X.δ i x) :=
  (NatTrans.naturality_apply (coneIncl X) (SimplexCategory.δ i).op x).symm
@[simp] theorem coneIncl_σ {X : SSet.{0}} {n : ℕ} (j : Fin (n + 1)) (x : X _⦋n⦌) :
    (coneSSet X).σ j ((coneIncl X).app (op ⦋n⦌) x) = (coneIncl X).app (op ⦋n + 1⦌) (X.σ j x) :=
  (NatTrans.naturality_apply (coneIncl X) (SimplexCategory.σ j).op x).symm

/-- Simplex morphism $\Delta^n \to \Delta^1$ sending $0,\dots,k$ to $0$ and $k+1,\dots,n$ to $1$. -/
@[expose]
def coneSplitHom {n : ℕ} (k l : ℕ) (_hkl : k + l + 1 = n) : ⦋n⦌ ⟶ ⦋1⦌ :=
  SimplexCategory.mkHom ⟨fun j ↦ if (j : ℕ) ≤ k then 0 else 1, fun _ _ hab ↦ by
    simp only [Fin.le_def] at hab ⊢
    split_ifs <;> first | exact le_rfl | exact Fin.zero_le _ | omega⟩

/-- Simplex morphism $\Delta^n \to \Delta^l$ shifting indices by $k + 1$ with saturation at $0$. -/
@[expose]
def coneShiftHom {n : ℕ} (k l : ℕ) (hkl : k + l + 1 = n) : ⦋n⦌ ⟶ ⦋l⦌ :=
  SimplexCategory.mkHom ⟨fun j ↦ ⟨j.val - (k + 1), by omega⟩, fun _ _ hab ↦ by
    simp only [Fin.le_def] at hab ⊢; omega⟩

/-- Tail inclusion $\Delta^l \to \Delta^n$ sending $i \mapsto k + 1 + i$. -/
@[expose]
def coneTailIncl {n : ℕ} (k l : ℕ) (hkl : k + l + 1 = n) : ⦋l⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.mkHom ⟨fun i ↦ ⟨k + 1 + i.val, by omega⟩, fun _ _ hab ↦ by
    simp only [Fin.le_def] at hab ⊢; omega⟩

/-- Simplex morphism $\Delta^n \to \Delta^{l+1}$ collapsing $0,\dots,k$ to $0$ and shifting the
tail by $k$. -/
@[expose]
def coneCollapseHom {n : ℕ} (k l : ℕ) (hkl : k + l + 1 = n) : ⦋n⦌ ⟶ ⦋l + 1⦌ :=
  SimplexCategory.mkHom ⟨fun j ↦ if (j : ℕ) ≤ k then 0 else ⟨j.val - k, by omega⟩,
    fun _ _ hab ↦ by simp only [Fin.le_def] at hab ⊢; split_ifs <;> dsimp <;> omega⟩

private def coneCellJoinData {X : SSet.{0}} {n : ℕ} (k l : ℕ) (hkl : k + l + 1 = n)
    (x : X _⦋l⦌) : SSet.JoinData Δ[n] Δ[0] X where
  p := SSet.stdSimplex.map (coneSplitHom k l hkl)
  left := SSet.stdSimplex.isTerminalObj₀.from _
  right := (SSet.joinFiber _ 1).ι ≫ SSet.stdSimplex.map (coneShiftHom k l hkl) ≫
    SSet.yonedaEquiv.symm x

/-- Join-cell simplex $(c_k, x) \in (CX)_n$ for $k + l + 1 = n$ and $x \in X_l$. -/
def coneCellSimplex {X : SSet.{0}} {n : ℕ} (k l : ℕ) (hkl : k + l + 1 = n)
    (x : X _⦋l⦌) : (coneSSet X) _⦋n⦌ := SSet.join.objEquiv.symm (coneCellJoinData k l hkl x)

/-- Cone-pair $(n + 1)$-simplex $(c, x) = (c_0, x) \in (CX)_{n + 1}$ associated with
$x \in X_n$. -/
@[expose]
def conePairSimplex {X : SSet.{0}} {n : ℕ} (x : X _⦋n⦌) : (coneSSet X) _⦋n + 1⦌ :=
  coneCellSimplex 0 n (by omega) x

theorem conePairSimplex_def {X : SSet.{0}} {n : ℕ} (x : X _⦋n⦌) :
    conePairSimplex x = coneCellSimplex 0 n (by omega) x := by rfl

private lemma objEquiv_coneCellSimplex {X : SSet.{0}} {n : ℕ} (k l : ℕ)
    (hkl : k + l + 1 = n) (x : X _⦋l⦌) :
    SSet.join.objEquiv (coneCellSimplex k l hkl x) = coneCellJoinData k l hkl x :=
  SSet.join.objEquiv.apply_symm_apply _

lemma objEquiv_coneCellSimplex_p {X : SSet.{0}} {n : ℕ} (k l : ℕ)
    (hkl : k + l + 1 = n) (x : X _⦋l⦌) :
    (SSet.join.objEquiv (coneCellSimplex k l hkl x)).p =
      SSet.stdSimplex.map (coneSplitHom k l hkl) :=
  congrArg SSet.JoinData.p (objEquiv_coneCellSimplex k l hkl x)

lemma objEquiv_inl_app {X : SSet.{0}} {n : ℕ} (z : (Δ[0] : SSet.{0}) _⦋n⦌) :
    SSet.join.objEquiv ((SSet.join.inl (Δ[0] : SSet.{0}) X).app (op ⦋n⦌) z) =
      (SSet.join.homEquiv (SSet.join.inl (Δ[0] : SSet.{0}) X)).precomp
        (SSet.yonedaEquiv.symm z) := by
  rw [← SSet.join.homEquiv_comp, SSet.join.homEquiv_apply, SSet.yonedaEquiv_symm_comp,
    SSet.join.univ_precomp_yonedaEquiv_symm]

lemma objEquiv_inr_app {X : SSet.{0}} {n : ℕ} (x : X _⦋n⦌) :
    SSet.join.objEquiv ((SSet.join.inr (Δ[0] : SSet.{0}) X).app (op ⦋n⦌) x) =
      (SSet.join.homEquiv (SSet.join.inr (Δ[0] : SSet.{0}) X)).precomp
        (SSet.yonedaEquiv.symm x) := by
  rw [← SSet.join.homEquiv_comp, SSet.join.homEquiv_apply, SSet.yonedaEquiv_symm_comp,
    SSet.join.univ_precomp_yonedaEquiv_symm]

lemma yonedaEquiv_stdSimplex_map_apply {m n : ℕ} (φ : ⦋m⦌ ⟶ ⦋n⦌) (j : Fin (m + 1)) :
    SSet.yonedaEquiv (SSet.stdSimplex.map.{0} φ) j = φ.toOrderHom j := by
  rw [SSet.yonedaEquiv_map, SSet.stdSimplex.objEquiv_symm_apply]

lemma coneCellSimplex_right_eval {X : SSet.{0}} {n a : ℕ} (k l : ℕ)
    (hkl : k + l + 1 = n) (x : X _⦋l⦌) (y : Δ[n] _⦋a⦌)
    (hy : y ∈ (SSet.joinFiber (SSet.join.objEquiv (coneCellSimplex k l hkl x)).p 1).obj _) :
    (SSet.join.objEquiv (coneCellSimplex k l hkl x)).right.app (op ⦋a⦌) ⟨y, hy⟩ =
      X.map (SSet.stdSimplex.objEquiv y ≫ coneShiftHom k l hkl).op x := by
  have heq := objEquiv_coneCellSimplex k l hkl x
  have hy' : y ∈ (SSet.joinFiber (coneCellJoinData k l hkl x).p 1).obj (op ⦋a⦌) := by rwa [← heq]
  refine (SSet.JoinData.congr_right_app heq y hy hy').trans ?_
  change (SSet.yonedaEquiv.symm x).app (op ⦋a⦌)
      ((SSet.stdSimplex.map (coneShiftHom k l hkl)).app (op ⦋a⦌) y) = _
  rw [SSet.yonedaEquiv_symm_app]; rfl

lemma coneIncl_right_eval {X : SSet.{0}} {n a : ℕ} (x : X _⦋n⦌) (y : Δ[n] _⦋a⦌)
    (hy : y ∈ (SSet.joinFiber (SSet.join.objEquiv ((coneIncl X).app (op ⦋n⦌) x)).p 1).obj _) :
    (SSet.join.objEquiv ((coneIncl X).app (op ⦋n⦌) x)).right.app (op ⦋a⦌) ⟨y, hy⟩ =
      X.map (SSet.stdSimplex.objEquiv y).op x := by
  have heq := objEquiv_inr_app x
  have hy₁ : y ∈ (SSet.joinFiber
      ((SSet.join.homEquiv (SSet.join.inr (Δ[0] : SSet.{0}) X)).precomp
        (SSet.yonedaEquiv.symm x)).p 1).obj (op ⦋a⦌) := by rwa [← heq]
  refine (SSet.JoinData.congr_right_app heq y hy hy₁).trans
    ((SSet.JoinData.precomp_right_app _ _ y hy₁).trans ?_)
  exact (SSet.join.homEquiv_inr_right_app ((SSet.yonedaEquiv.symm x).app (op ⦋a⦌) y)
    hy₁).trans (SSet.yonedaEquiv_symm_app x y)

lemma coneCellSimplex_map_of_le {X : SSet.{0}} {m n k l : ℕ}
    (hkl : k + l + 1 = n) (x : X _⦋l⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (hθ : ∀ t : Fin (m + 1), (θ.toOrderHom t : ℕ) ≤ k) :
    (coneSSet X).map θ.op (coneCellSimplex k l hkl x) = coneDegenerateVertex X m := by
  apply SSet.join.objEquiv.injective; rw [SSet.join.objEquiv_map]
  refine SSet.JoinData.ext ?_ (fun _ _ _ _ ↦ stdSimplex_zero_eq _ _) (fun q y hy _ ↦ ?_)
  · apply SSet.yonedaEquiv.injective; refine SSet.stdSimplex.ext _ _ fun t ↦ ?_
    rw [SSet.JoinData.precomp_p, objEquiv_coneCellSimplex_p, ← SSet.stdSimplex.map_comp,
      yonedaEquiv_stdSimplex_map_apply]
    change (if (θ.toOrderHom t : ℕ) ≤ k then (0 : Fin 2) else 1) = _
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (hθ t) h, coneDegenerateVertex, objEquiv_inl_app,
      SSet.JoinData.precomp_p, SSet.join.homEquiv_p, SSet.join.inl_π, SSet.yonedaEquiv_comp,
      SSet.stdSimplex.const_app_apply]
  · exfalso; obtain ⟨q⟩ := q; induction q using SimplexCategory.rec with | _ a =>
      have hy0 := SSet.yonedaEquiv_apply_of_mem_joinFiber hy 0
      rw [SSet.JoinData.precomp_p, objEquiv_coneCellSimplex_p, ← SSet.stdSimplex.map_comp,
        yonedaEquiv_stdSimplex_map_apply] at hy0
      change (if (θ.toOrderHom (y 0) : ℕ) ≤ k then (0 : Fin 2) else 1) = 1 at hy0
      split_ifs at hy0 with h <;> [exact absurd hy0 (by decide); exact h (hθ (y 0))]

lemma coneCellSimplex_map_of_gt {X : SSet.{0}} {m n k l : ℕ}
    (hkl : k + l + 1 = n) (x : X _⦋l⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (hθ : ∀ t : Fin (m + 1), k < (θ.toOrderHom t : ℕ)) :
    (coneSSet X).map θ.op (coneCellSimplex k l hkl x) =
      (coneIncl X).app (op ⦋m⦌) (X.map (θ ≫ coneShiftHom k l hkl).op x) := by
  apply SSet.join.objEquiv.injective; rw [SSet.join.objEquiv_map]
  refine SSet.JoinData.ext ?_ (fun q y hy _ ↦ ?_) (fun q y hy hy' ↦ ?_)
  · apply SSet.yonedaEquiv.injective; refine SSet.stdSimplex.ext _ _ fun t ↦ ?_
    rw [SSet.JoinData.precomp_p, objEquiv_coneCellSimplex_p, ← SSet.stdSimplex.map_comp,
      yonedaEquiv_stdSimplex_map_apply]
    change (if (θ.toOrderHom t : ℕ) ≤ k then (0 : Fin 2) else 1) = _
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (hθ t) (not_lt.2 h), coneIncl_def, objEquiv_inr_app,
      SSet.JoinData.precomp_p, SSet.join.homEquiv_p, SSet.join.inr_π, SSet.yonedaEquiv_comp,
      SSet.stdSimplex.const_app_apply]
  · exfalso; obtain ⟨q⟩ := q; induction q using SimplexCategory.rec with | _ a =>
      have hy0 := SSet.yonedaEquiv_apply_of_mem_joinFiber hy 0
      rw [SSet.JoinData.precomp_p, objEquiv_coneCellSimplex_p, ← SSet.stdSimplex.map_comp,
        yonedaEquiv_stdSimplex_map_apply] at hy0
      change (if (θ.toOrderHom (y 0) : ℕ) ≤ k then (0 : Fin 2) else 1) = 0 at hy0
      split_ifs at hy0 with h
      · exact absurd (hθ (y 0)) (not_lt.2 h)
      · exact absurd hy0 (by decide)
  · obtain ⟨q⟩ := q; induction q using SimplexCategory.rec with | _ a =>
      refine (SSet.JoinData.precomp_right_app _ _ y hy).trans
        ((coneCellSimplex_right_eval k l hkl x _ hy).trans
          (Eq.trans ?_ (coneIncl_right_eval _ y hy').symm))
      rw [← Functor.map_comp_apply]; rfl

lemma coneCellSimplex_map_split {X : SSet.{0}} {m n k l k' l' : ℕ}
    (hkl : k + l + 1 = n) (hkl' : k' + l' + 1 = m) (x : X _⦋l⦌) (θ : ⦋m⦌ ⟶ ⦋n⦌)
    (hiff : ∀ t : Fin (m + 1), (t : ℕ) ≤ k' ↔ (θ.toOrderHom t : ℕ) ≤ k) :
    (coneSSet X).map θ.op (coneCellSimplex k l hkl x) =
      coneCellSimplex k' l' hkl'
        (X.map (coneTailIncl k' l' hkl' ≫ θ ≫ coneShiftHom k l hkl).op x) := by
  apply SSet.join.objEquiv.injective; rw [SSet.join.objEquiv_map]
  refine SSet.JoinData.ext ?_ (fun _ _ _ _ ↦ stdSimplex_zero_eq _ _) (fun q y hy hy' ↦ ?_)
  · apply SSet.yonedaEquiv.injective; refine SSet.stdSimplex.ext _ _ fun t ↦ ?_
    rw [SSet.JoinData.precomp_p, objEquiv_coneCellSimplex_p, ← SSet.stdSimplex.map_comp,
      yonedaEquiv_stdSimplex_map_apply, objEquiv_coneCellSimplex_p,
      yonedaEquiv_stdSimplex_map_apply]
    change (if (θ.toOrderHom t : ℕ) ≤ k then (0 : Fin 2) else 1) = if (t : ℕ) ≤ k' then 0 else 1
    by_cases ht : (t : ℕ) ≤ k'
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ((hiff t).1 ht) h,
        ite_eq_left_iff.mpr fun h ↦ absurd ht h]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd ((hiff t).2 h) ht,
        ite_eq_right_iff.mpr fun h ↦ absurd h ht]
  · obtain ⟨q⟩ := q; induction q using SimplexCategory.rec with | _ a =>
      refine (SSet.JoinData.precomp_right_app _ _ y hy).trans
        ((coneCellSimplex_right_eval k l hkl x _ hy).trans
          (Eq.trans ?_ (coneCellSimplex_right_eval k' l' hkl' _ y hy').symm))
      rw [← Functor.map_comp_apply, ← op_comp]
      refine congrArg (fun φ : ⦋a⦌ ⟶ ⦋l⦌ ↦ X.map φ.op x) (simplexHom_ext fun t ↦ ?_)
      have hyt := SSet.yonedaEquiv_apply_of_mem_joinFiber hy' t
      rw [objEquiv_coneCellSimplex_p, yonedaEquiv_stdSimplex_map_apply] at hyt
      change (if (y t : ℕ) ≤ k' then (0 : Fin 2) else 1) = 1 at hyt
      have hgt : k' < (y t : ℕ) := by
        by_contra hle; split_ifs at hyt with h
        · exact absurd hyt (by decide)
        · exact h (not_lt.1 hle)
      have hy_eq : (⟨k' + 1 + ((y t).val - (k' + 1)), by dsimp; omega⟩ : Fin (m + 1)) = y t :=
        Fin.ext (by dsimp; omega)
      change (θ.toOrderHom (y t)).val - (k + 1) =
        (θ.toOrderHom ⟨k' + 1 + ((y t).val - (k' + 1)), by dsimp; omega⟩).val - (k + 1)
      rw [hy_eq]

lemma fin_val_succAbove {n : ℕ} (i : Fin (n + 2)) (t : Fin (n + 1)) :
    (i.succAbove t : ℕ) = if (t : ℕ) < (i : ℕ) then (t : ℕ) else (t : ℕ) + 1 := by
  by_cases h : t.castSucc < i
  · rw [Fin.succAbove_of_castSucc_lt _ _ h]; split_ifs with hlt <;> [rfl; exact absurd h hlt]
  · rw [Fin.succAbove_of_le_castSucc _ _ (not_lt.1 h)]
    split_ifs with hlt <;> [exact absurd hlt h; rfl]

private lemma fin_val_predAbove {n : ℕ} (j : Fin (n + 1)) (t : Fin (n + 2)) :
    (j.predAbove t : ℕ) = if (t : ℕ) ≤ (j : ℕ) then (t : ℕ) else (t : ℕ) - 1 := by
  by_cases h : t ≤ j.castSucc
  · rw [Fin.predAbove_of_le_castSucc _ _ h]; split_ifs with hle <;> [rfl; exact absurd h hle]
  · rw [Fin.predAbove_of_castSucc_lt _ _ (not_le.1 h)]
    split_ifs with hle <;> [exact absurd hle h; rfl]

/-- Face map $d_i(c_k, x) = (c_{k-1}, x)$ for $i \le k$ and $k \ge 1$. -/
theorem coneCellSimplex_δ_le {X : SSet.{0}} {n k' l : ℕ} (hkl : k' + 1 + l + 1 = n + 1)
    (i : Fin (n + 2)) (hi : (i : ℕ) ≤ k' + 1) (x : X _⦋l⦌) :
    (coneSSet X).δ i (coneCellSimplex (k' + 1) l hkl x) = coneCellSimplex k' l (by omega) x := by
  refine (coneCellSimplex_map_split (k' := k') (l' := l) hkl (by omega) x (SimplexCategory.δ i)
      fun t ↦ by change (t : ℕ) ≤ k' ↔ (i.succAbove t : ℕ) ≤ k' + 1
                 rw [fin_val_succAbove]; split_ifs <;> omega).trans ?_
  have hid : coneTailIncl k' l (by omega) ≫ SimplexCategory.δ i ≫
      coneShiftHom (k' + 1) l hkl = 𝟙 ⦋l⦌ := simplexHom_ext fun u ↦ by
    have hu := u.isLt; change (i.succAbove ⟨k' + 1 + u.val, by omega⟩).val - (k' + 2) = u.val
    rw [fin_val_succAbove]; split_ifs <;> dsimp at * <;> omega
  rw [hid, op_id, X.map_id]; rfl

/-- Zeroth face $d_0(c_0, x) = i(x)$ for $x \in X_n$ (`\label{def:cone}`, $(c_{-1}, x) = x$). -/
theorem coneCellSimplex_δ_zero {X : SSet.{0}} {n : ℕ} (hkl : 0 + n + 1 = n + 1) (x : X _⦋n⦌) :
    (coneSSet X).δ 0 (coneCellSimplex 0 n hkl x) = (coneIncl X).app (op ⦋n⦌) x := by
  refine (coneCellSimplex_map_of_gt (k := 0) (l := n) hkl x (SimplexCategory.δ 0) fun t ↦ by
      change 0 < ((0 : Fin (n + 2)).succAbove t : ℕ)
      rw [fin_val_succAbove, Fin.val_zero]; split_ifs <;> omega).trans ?_
  have hid : SimplexCategory.δ (0 : Fin (n + 2)) ≫ coneShiftHom 0 n hkl = 𝟙 ⦋n⦌ :=
    simplexHom_ext fun u ↦ by
      change ((0 : Fin (n + 2)).succAbove u).val - 1 = u.val
      rw [fin_val_succAbove, Fin.val_zero]; split_ifs <;> omega
  rw [hid, op_id, X.map_id]; rfl

/-- Face map $d_i(c_k, x) = (c_k, d_{i - 1 - k} x)$ for $i > k$ and $l \ge 1$. -/
theorem coneCellSimplex_δ_gt {X : SSet.{0}} {n k l' : ℕ}
    (hkl : k + (l' + 1) + 1 = n + 1) (i : Fin (n + 2)) (hi : k < (i : ℕ)) (x : X _⦋l' + 1⦌) :
    (coneSSet X).δ i (coneCellSimplex k (l' + 1) hkl x) =
      coneCellSimplex k l' (by omega) (X.δ ⟨i.val - (k + 1), by omega⟩ x) := by
  refine (coneCellSimplex_map_split (k' := k) (l' := l') hkl (by omega) x (SimplexCategory.δ i)
      fun t ↦ by change (t : ℕ) ≤ k ↔ (i.succAbove t : ℕ) ≤ k
                 rw [fin_val_succAbove]; split_ifs <;> omega).trans ?_
  have hδ : coneTailIncl k l' (by omega) ≫ SimplexCategory.δ i ≫
      coneShiftHom k (l' + 1) hkl = SimplexCategory.δ ⟨i.val - (k + 1), by omega⟩ :=
    simplexHom_ext fun u ↦ by
      have hu := u.isLt
      change (i.succAbove ⟨k + 1 + u.val, by omega⟩).val - (k + 1) =
        ((⟨i.val - (k + 1), by omega⟩ : Fin (l' + 2)).succAbove u).val
      rw [fin_val_succAbove, fin_val_succAbove]; split_ifs <;> dsimp at * <;> omega
  rw [hδ]; rfl

/-- Face map $d_{k + 1}(c_k, x) = c_k$ for $l = 0$ and $i > k$. -/
theorem coneCellSimplex_δ_last_zero {X : SSet.{0}} {n k : ℕ}
    (hkl : k + 0 + 1 = n + 1) (i : Fin (n + 2)) (hi : k < (i : ℕ)) (x : X _⦋0⦌) :
    (coneSSet X).δ i (coneCellSimplex k 0 hkl x) = coneDegenerateVertex X n := by
  refine coneCellSimplex_map_of_le (k := k) (l := 0) hkl x (SimplexCategory.δ i) fun t ↦ ?_
  change (i.succAbove t : ℕ) ≤ k; rw [fin_val_succAbove]; split_ifs <;> omega

/-- Degeneracy map $s_j(c_k, x) = (c_{k+1}, x)$ for $j \le k$. -/
theorem coneCellSimplex_σ_le {X : SSet.{0}} {n k l : ℕ} (hkl : k + l + 1 = n)
    (j : Fin (n + 1)) (hj : (j : ℕ) ≤ k) (x : X _⦋l⦌) :
    (coneSSet X).σ j (coneCellSimplex k l hkl x) = coneCellSimplex (k + 1) l (by omega) x := by
  refine (coneCellSimplex_map_split (k' := k + 1) (l' := l) hkl (by omega) x (SimplexCategory.σ j)
      fun t ↦ by change (t : ℕ) ≤ k + 1 ↔ (j.predAbove t : ℕ) ≤ k
                 rw [fin_val_predAbove]; split_ifs <;> omega).trans ?_
  have hid : coneTailIncl (k + 1) l (by omega) ≫ SimplexCategory.σ j ≫
      coneShiftHom k l hkl = 𝟙 ⦋l⦌ := simplexHom_ext fun u ↦ by
    have hu := u.isLt; change (j.predAbove ⟨k + 2 + u.val, by omega⟩).val - (k + 1) = u.val
    rw [fin_val_predAbove]; split_ifs <;> dsimp at * <;> omega
  rw [hid, op_id, X.map_id]; rfl

/-- Degeneracy map $s_j(c_k, x) = (c_k, s_{j - 1 - k} x)$ for $j > k$. -/
theorem coneCellSimplex_σ_gt {X : SSet.{0}} {n k l : ℕ} (hkl : k + l + 1 = n)
    (j : Fin (n + 1)) (hj : k < (j : ℕ)) (x : X _⦋l⦌) :
    (coneSSet X).σ j (coneCellSimplex k l hkl x) =
      coneCellSimplex k (l + 1) (by omega) (X.σ ⟨j.val - (k + 1), by omega⟩ x) := by
  refine (coneCellSimplex_map_split (k' := k) (l' := l + 1) hkl (by omega) x (SimplexCategory.σ j)
      fun t ↦ by change (t : ℕ) ≤ k ↔ (j.predAbove t : ℕ) ≤ k
                 rw [fin_val_predAbove]; split_ifs <;> omega).trans ?_
  have hσ : coneTailIncl k (l + 1) (by omega) ≫ SimplexCategory.σ j ≫
      coneShiftHom k l hkl = SimplexCategory.σ ⟨j.val - (k + 1), by omega⟩ :=
    simplexHom_ext fun u ↦ by
      have hu := u.isLt
      change (j.predAbove ⟨k + 1 + u.val, by omega⟩).val - (k + 1) =
        ((⟨j.val - (k + 1), by omega⟩ : Fin (l + 1)).predAbove u).val
      rw [fin_val_predAbove, fin_val_predAbove]; split_ifs <;> dsimp at * <;> omega
  rw [hσ]; rfl

@[simp] theorem conePairSimplex_δ_zero {X : SSet.{0}} {n : ℕ} (x : X _⦋n⦌) :
    (coneSSet X).δ 0 (conePairSimplex x) = (coneIncl X).app (op ⦋n⦌) x :=
  coneCellSimplex_δ_zero (by omega) x
@[simp] theorem conePairSimplex_δ_one_zero {X : SSet.{0}} (x : X _⦋0⦌) :
    (coneSSet X).δ 1 (conePairSimplex x) = coneVertex X :=
  coneCellSimplex_δ_last_zero (n := 0) (k := 0) rfl 1 (by decide) x
@[simp] theorem conePairSimplex_δ_succ {X : SSet.{0}} {n : ℕ} (i : Fin (n + 2)) (x : X _⦋n + 1⦌) :
    (coneSSet X).δ i.succ (conePairSimplex x) = conePairSimplex (X.δ i x) :=
  coneCellSimplex_δ_gt (k := 0) (l' := n) (by omega) i.succ (Fin.succ_pos i) x
@[simp] theorem conePairSimplex_σ_zero {X : SSet.{0}} {n : ℕ} (x : X _⦋n⦌) :
    (coneSSet X).σ 0 (conePairSimplex x) = coneCellSimplex 1 n (by omega) x :=
  coneCellSimplex_σ_le (n := n + 1) (k := 0) (l := n) (by omega) 0 (by simp) x
@[simp] theorem conePairSimplex_σ_succ {X : SSet.{0}} {n : ℕ} (j : Fin (n + 1)) (x : X _⦋n⦌) :
    (coneSSet X).σ j.succ (conePairSimplex x) = conePairSimplex (X.σ j x) :=
  coneCellSimplex_σ_gt (n := n + 1) (k := 0) (l := n) (by omega) j.succ (Fin.succ_pos j) x

@[simp] theorem conePairSimplex_map {X : SSet.{0}} {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : X _⦋n⦌) :
    (coneSSet X).map (SimplexCategory.joinInitialVertex.map θ).op (conePairSimplex x) =
      conePairSimplex (X.map θ.op x) := by
  let θ' : ⦋m + 1⦌ ⟶ ⦋n + 1⦌ := SimplexCategory.joinInitialVertex.map θ
  refine (coneCellSimplex_map_split (k := 0) (l := n) (k' := 0) (l' := m)
      (by omega) (by omega) x θ' fun t ↦ ?_).trans ?_
  · cases t using Fin.cases with
    | zero =>
      change (0 : ℕ) ≤ 0 ↔ ((SimplexCategory.joinInitialVertex.map θ).toOrderHom 0 : ℕ) ≤ 0
      rw [SimplexCategory.joinInitialVertex_map_zero]; simp
    | succ j =>
      change (j.succ : ℕ) ≤ 0 ↔
        ((SimplexCategory.joinInitialVertex.map θ).toOrderHom j.succ : ℕ) ≤ 0
      rw [SimplexCategory.joinInitialVertex_map_succ]; simp
  · have hθ : coneTailIncl 0 m (by omega) ≫ θ' ≫ coneShiftHom 0 n (by omega) = θ :=
      simplexHom_ext fun u ↦ by
        let f₀ : Fin (m + 2) := ⟨0 + 1 + u.val, by omega⟩
        have hstep : ((SimplexCategory.joinInitialVertex.map θ).toOrderHom f₀).val =
            ((SimplexCategory.joinInitialVertex.map θ).toOrderHom u.succ).val :=
          congrArg (fun t : Fin (m + 2) ↦
            ((SimplexCategory.joinInitialVertex.map θ).toOrderHom t).val)
            (Fin.ext (by dsimp [f₀]; omega))
        change ((SimplexCategory.joinInitialVertex.map θ).toOrderHom f₀).val - 1 =
          (θ.toOrderHom u).val
        rw [hstep, SimplexCategory.joinInitialVertex_map_succ]; simp
    rw [hθ]; rfl

@[simp] theorem coneMap_coneCellSimplex {X Y : SSet.{0}} (f : X ⟶ Y) {n k l : ℕ}
    (hkl : k + l + 1 = n) (x : X _⦋l⦌) :
    (coneMap f).app (op ⦋n⦌) (coneCellSimplex k l hkl x) =
      coneCellSimplex k l hkl (f.app (op ⦋l⦌) x) := by
  apply SSet.join.objEquiv.injective; dsimp only [coneMap]; rw [SSet.join.objEquiv_map_app]
  refine SSet.JoinData.ext ?_ (fun _ _ _ _ ↦ stdSimplex_zero_eq _ _) (fun q y hy hy' ↦ ?_)
  · rw [SSet.JoinData.postcomp_p, objEquiv_coneCellSimplex_p, objEquiv_coneCellSimplex_p]
  · obtain ⟨q⟩ := q; induction q using SimplexCategory.rec with | _ a =>
      have hy₁ := hy; rw [SSet.JoinData.postcomp_p] at hy₁
      exact (SSet.JoinData.postcomp_right_app _ _ _ y hy).trans
        ((congrArg (f.app (op ⦋a⦌)) (coneCellSimplex_right_eval k l hkl x y hy₁)).trans
          ((f.naturality_apply (SSet.stdSimplex.objEquiv y ≫ coneShiftHom k l hkl).op x).trans
            (coneCellSimplex_right_eval k l hkl _ y hy').symm))

@[simp] theorem coneMap_conePairSimplex {X Y : SSet.{0}} (f : X ⟶ Y) {n : ℕ} (x : X _⦋n⦌) :
    (coneMap f).app (op ⦋n + 1⦌) (conePairSimplex x) = conePairSimplex (f.app (op ⦋n⦌) x) :=
  coneMap_coneCellSimplex f (by omega) x

/-- Construct a morphism of simplicial sets $A \to B$ from degreewise maps and naturality. -/
@[expose]
def ssetHomMk {A B : SSet.{0}} (appFun : ∀ n : ℕ, A _⦋n⦌ → B _⦋n⦌)
    (hnat : ∀ {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : A _⦋n⦌),
      appFun m (A.map θ.op x) = B.map θ.op (appFun n x)) : A ⟶ B where
  app q := ↾appFun q.unop.len
  naturality q₁ q₂ f := by
    obtain ⟨q₁⟩ := q₁; obtain ⟨q₂⟩ := q₂
    induction q₁ using SimplexCategory.rec with | _ n =>
    induction q₂ using SimplexCategory.rec with | _ m =>
    exact ConcreteCategory.hom_ext _ _ fun x ↦ hnat f.unop x

/-- Canonical simplicial map $X \to \mathrm{Dec}^0(CX)$ sending $x \in X_n$ to
$(c, x) \in (CX)_{n + 1}$. -/
@[expose]
def conePairMap (X : SSet.{0}) :
    X ⟶ (SimplicialObject.decalage (Type 0)).obj (coneSSet X) :=
  ssetHomMk (fun _ ↦ conePairSimplex) fun θ x ↦ (conePairSimplex_map θ x).symm

@[simp, grind =] theorem conePairMap_app (X : SSet.{0}) {n : ℕ} (x : X _⦋n⦌) :
    (conePairMap X).app (op ⦋n⦌) x = conePairSimplex x := by rfl

end Papers.arxiv_2412_10963
