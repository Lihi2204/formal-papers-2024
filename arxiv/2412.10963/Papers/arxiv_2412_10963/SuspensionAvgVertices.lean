module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aziz Kharoof, "The geometry of simplicial
   distributions on suspension scenarios", arXiv:2412.10963 (v1),
   https://arxiv.org/abs/2412.10963v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_10963/README.md. -/

public import Papers.arxiv_2412_10963.SuspensionScenarios
public import Papers.arxiv_2412_10963.CHSHScenario
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Geometry.Convex.ConvexSpace.Defs

/-!
# Suspension Vertices from Complete Collections of Average Distributions

Formalizes Section 5.3 of `arXiv:2412.10963v1`:

1. **Average group distributions on $\Delta_{\mathbb{Z}_m}$ and $L^{(2)}$**: embeds the average
   group $\{S^r\}_{r \in \mathbb{Z}_m} \subseteq D(\mathbb{Z}_m^2)$ as $1$-simplex distributions
   `avgDist1 m r` on $(\Delta_{\mathbb{Z}_m})_1$ and constructs the edge-pair simplicial
   distributions `avgLineDist m r s` on $(L^{(2)}, \Delta_{\mathbb{Z}_m})$.
2. **Complete collections of average distributions**:
   defines `IsCompleteAvgCollection` and establishes completeness for every pair of permutations
   (`isCompleteAvgCollection_avgLineDist`) and for Example `ex:compIXexam`
   (`compAvgCollectionExam`).
3. **General uniqueness lemma**: proves that for all $(m!)^2$ complete
   collections of average distributions $\{q^j\}_{j \in \mathbb{Z}_m}$ on
   $(L^{(2)}, \Delta_{\mathbb{Z}_m})$, the balance equation
   $\sum_j \lambda_j q^j = \sum_j \mu_j (\psi \cdot q^j)$ forces
   $\lambda_j = \mu_j = \frac{1}{m}$ for every $j \in \mathbb{Z}_m$
   (`eq_uniform_of_iConvexComb_avg_eq_sMapAct`).
4. **Contextual suspension vertices**: constructs `suspAvgVertex` on
   $(\Sigma X, \Delta_{\mathbb{Z}_m})$ and proves it is a vertex (`isVertex_suspAvgVertex` for
   $m \ne 0$) and contextual for $m \ge 2$ (`isContextual_suspAvgVertex`).
5. **CHSH / Barrett et al. Equation (28) vertex**: constructs the contextual vertex
   `chshBarrettEq28` in $\mathrm{sDist}(\Sigma C_4, \Delta_{\mathbb{Z}_2})$ from the pair of
   PR boxes $p^0, p^1$ and proves it is a contextual vertex.

## Main declarations

- `Papers.arxiv_2412_10963.avgDist1`, `Papers.arxiv_2412_10963.avgLineDist`: average group
  distributions on $(\Delta_{\mathbb{Z}_m})_1$ and $(L^{(2)}, \Delta_{\mathbb{Z}_m})$.
- `Papers.arxiv_2412_10963.IsCompleteAvgCollection`,
  `Papers.arxiv_2412_10963.compAvgCollectionExam`: complete collections of average
  distributions (`def:compIX`, `ex:compIXexam`).
- `Papers.arxiv_2412_10963.psiAvg`,
  `Papers.arxiv_2412_10963.eq_uniform_of_iConvexComb_avg_eq_sMapAct`: general uniqueness lemma
  for all $(m!)^2$ complete collections (`lem:XIVert`).
- `Papers.arxiv_2412_10963.suspAvgVertex`, `Papers.arxiv_2412_10963.isVertex_suspAvgVertex`,
  `Papers.arxiv_2412_10963.isContextual_suspAvgVertex`: second class of contextual vertices on
  suspension scenarios (`pro:ConVertResult2`).
- `Papers.arxiv_2412_10963.chshAvgP`, `Papers.arxiv_2412_10963.chshAvgActPsi`,
  `Papers.arxiv_2412_10963.chshBarrettEq28`,
  `Papers.arxiv_2412_10963.isContextual_and_isVertex_chshBarrettEq28`: CHSH contextual vertex
  representing Barrett et al. Eq. (28).

## Source correspondence

- Section 5.3 of `main.tex` (`arXiv:2412.10963v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_10963

open CategoryTheory Simplicial Opposite Convexity

/-! ### 1. Average Group Distributions on $\Delta_{\mathbb{Z}_m}$ and $L^{(2)}$ -/

private lemma deltaZMod0_eta {m : ℕ} (y : (deltaZMod m) _⦋0⦌) : y = deltaZMod0 (y 0) :=
  funext fun i ↦ by fin_cases i; rfl

private lemma deltaZMod1_eta {m : ℕ} (y : (deltaZMod m) _⦋1⦌) : y = deltaZMod1 (y 0) (y 1) :=
  funext fun i ↦ by fin_cases i <;> rfl

private lemma deltaZMod1_injective {m : ℕ} :
    Function.Injective (fun x : ZMod m × ZMod m ↦ deltaZMod1 x.1 x.2) :=
  fun _ _ h ↦ Prod.ext (congrFun h 0) (congrFun h 1)

private lemma deltaZMod0_injective {m : ℕ} :
    Function.Injective (deltaZMod0 (m := m)) :=
  fun _ _ h ↦ congrFun h 0

private lemma deltaZMod1_sub {m : ℕ} (a b c d : ZMod m) :
    deltaZMod1 a b - deltaZMod1 c d = deltaZMod1 (a - c) (b - d) :=
  funext fun i ↦ by fin_cases i <;> rfl

/-- The $r$-th element $S^r$ of the average group viewed as a probability distribution on
$(\Delta_{\mathbb{Z}_m})_1$, assigning weight $1/m$ to $(a, a + r)$ for each $a \in \mathbb{Z}_m$
and $0$ otherwise. -/
noncomputable def avgDist1 (m : ℕ) [NeZero m] (r : ZMod m) :
    StdSimplex ℝ ((deltaZMod m) _⦋1⦌) :=
  (avgElem m r).map (fun x ↦ deltaZMod1 x.1 x.2)

theorem avgDist1_def (m : ℕ) [NeZero m] (r : ZMod m) :
    avgDist1 m r = (avgElem m r).map (fun x ↦ deltaZMod1 x.1 x.2) := by rfl

@[simp, grind =]
theorem avgDist1_weights_apply (m : ℕ) [NeZero m] (r a b : ZMod m) :
    (avgDist1 m r).weights (deltaZMod1 a b) = if b = a + r then (m : ℝ)⁻¹ else 0 := by
  rw [avgDist1_def, StdSimplex.weights_map_apply_of_injective deltaZMod1_injective
    (avgElem m r) (a, b), avgElem_weights_apply]

theorem avgDist1_weights (m : ℕ) [NeZero m] (r : ZMod m) (y : (deltaZMod m) _⦋1⦌) :
    (avgDist1 m r).weights y = if y 1 = y 0 + r then (m : ℝ)⁻¹ else 0 := by
  conv_lhs => rw [deltaZMod1_eta y]
  exact avgDist1_weights_apply m r (y 0) (y 1)

/-- Distinct shifts $r \in \mathbb{Z}_m$ yield distinct distributions `avgDist1 m r`. -/
theorem avgDist1_injective (m : ℕ) [NeZero m] : Function.Injective (avgDist1 m) := by
  intro r₁ r₂ h
  have hw := congrArg (fun d : StdSimplex ℝ ((deltaZMod m) _⦋1⦌) ↦
    d.weights (deltaZMod1 0 r₁)) h
  rw [avgDist1_weights_apply, avgDist1_weights_apply, zero_add, zero_add] at hw
  simp only [↓reduceIte] at hw
  have hm : (m : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne m))
  by_contra hne
  rw [ite_eq_right_iff.2 fun h0 ↦ absurd h0 hne] at hw
  exact hm hw

/-- Both face maps $D(d_0)$ and $D(d_1)$ send every average group element $S^r$ to the uniform
distribution on $(\Delta_{\mathbb{Z}_m})_0$ (remark after `\label{def:compIX}`). -/
theorem avgDist1_map_δ (m : ℕ) [NeZero m] (r : ZMod m) (i : Fin 2) :
    (avgDist1 m r).map ((deltaZMod m).δ i) = (uniformStdSimplex (ZMod m)).map deltaZMod0 := by
  rw [avgDist1_def, avgElem_def, StdSimplex.map_map, StdSimplex.map_map]
  ext y
  rw [deltaZMod0_eta y]
  fin_cases i
  · change ((uniformStdSimplex (ZMod m)).map
        (fun a ↦ (deltaZMod m).δ 0 (deltaZMod1 a (a + r)))).weights (deltaZMod0 (y 0)) = _
    have hcomp : (fun a : ZMod m ↦ (deltaZMod m).δ 0 (deltaZMod1 a (a + r))) =
        fun a ↦ deltaZMod0 (a + r) := funext fun a ↦ deltaZMod1_δ_zero a (a + r)
    have hinj : Function.Injective (fun a : ZMod m ↦ deltaZMod0 (a + r)) := fun _ _ h ↦
      add_right_cancel (deltaZMod0_injective h)
    have hy : deltaZMod0 (y 0) = deltaZMod0 ((y 0 - r) + r) := by rw [sub_add_cancel]
    rw [hcomp, hy, StdSimplex.weights_map_apply_of_injective hinj,
      ← hy, StdSimplex.weights_map_apply_of_injective deltaZMod0_injective,
      uniformStdSimplex_weights_apply, uniformStdSimplex_weights_apply]
  · change ((uniformStdSimplex (ZMod m)).map
        (fun a ↦ (deltaZMod m).δ 1 (deltaZMod1 a (a + r)))).weights (deltaZMod0 (y 0)) = _
    have hcomp : (fun a : ZMod m ↦ (deltaZMod m).δ 1 (deltaZMod1 a (a + r))) = deltaZMod0 :=
      funext fun a ↦ deltaZMod1_δ_one a (a + r)
    rw [hcomp]

private noncomputable def avgVertexSimplex (m : ℕ) [NeZero m] (n : ℕ) :
    StdSimplex ℝ ((deltaZMod m) _⦋n⦌) :=
  ((uniformStdSimplex (ZMod m)).map deltaZMod0).map
    ((deltaZMod m).map (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0).op)

private def lineNondegenHom {k : SimplexCategoryᵒᵖ} (x : (lineSSet 2).obj k) :
    k.unop ⟶ ⦋1⦌ :=
  SimplexCategory.Hom.mk ⟨fun i ↦ if x.1 i = x.1 0 then 0 else 1, fun i j hij ↦ by
    by_cases hi : x.1 i = x.1 0
    · simp [hi]
    · have hj : x.1 j ≠ x.1 0 := fun hj ↦
        hi (le_antisymm (hj ▸ x.1.monotone hij) (x.1.monotone (Fin.zero_le i)))
      simp [hi, hj]⟩

private lemma lineNondegenHom_apply {k : SimplexCategoryᵒᵖ} (x : (lineSSet 2).obj k)
    (i : Fin (k.unop.len + 1)) :
    (lineNondegenHom x).toOrderHom i = if x.1 i = x.1 0 then 0 else 1 := by rfl

private noncomputable def avgLineDistApp (m : ℕ) [NeZero m] (r s : ZMod m)
    {k : SimplexCategoryᵒᵖ} (x : (lineSSet 2).obj k) :
    StdSimplex ℝ ((deltaZMod m).obj k) :=
  if x.1 (Fin.last k.unop.len) = x.1 0 then
    avgVertexSimplex m k.unop.len
  else
    (avgDist1 m (if (x.1 0 : ℕ) = 0 then r else s)).map
      ((deltaZMod m).map (lineNondegenHom x).op)

/-- Construct the simplicial distribution on $(L^{(2)}, \Delta_{\mathbb{Z}_m})$ assigning
$S^r$ to edge $\sigma_1$ (`lineEdge 2 0`), $S^s$ to edge $\sigma_2$ (`lineEdge 2 1`), and the
uniform distribution on $\mathbb{Z}_m$ to all vertices. -/
noncomputable def avgLineDist (m : ℕ) [NeZero m] (r s : ZMod m) :
    sDist (lineSSet 2) (deltaZMod m) where
  app k := ↾avgLineDistApp m r s (k := k)
  naturality k₁ k₂ g := ConcreteCategory.hom_ext _ _ fun x ↦ by
    change avgLineDistApp m r s ((lineSSet 2).map g x) =
      (avgLineDistApp m r s x).map ((deltaZMod m).map g)
    have hconst_map : ∀ {a b : SimplexCategoryᵒᵖ} (f : a ⟶ b),
        (avgVertexSimplex m a.unop.len).map ((deltaZMod m).map f) =
          avgVertexSimplex m b.unop.len := fun {a b} f ↦ by
      dsimp only [avgVertexSimplex]
      rw [StdSimplex.map_map]
      have hfac : f.unop ≫ SimplexCategory.const a.unop ⦋0⦌ 0 =
          SimplexCategory.const b.unop ⦋0⦌ 0 :=
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ Fin.eq_zero _))
      refine congrArg (fun h ↦ StdSimplex.map h _) (funext fun z ↦ ?_)
      change ((deltaZMod m).map (SimplexCategory.const a.unop ⦋0⦌ 0).op ≫
          (deltaZMod m).map f) z =
        ((deltaZMod m).map (SimplexCategory.const b.unop ⦋0⦌ 0).op) z
      change ((deltaZMod m).map (f.unop ≫ SimplexCategory.const a.unop ⦋0⦌ 0).op) z = _
      rw [hfac]
    dsimp only [avgLineDistApp]
    by_cases hx : x.1 (Fin.last k₁.unop.len) = x.1 0
    · have hy_ord : ∀ i : Fin (k₂.unop.len + 1),
          ((lineSSet 2).map g x).1 i = x.1 0 := fun i ↦
        le_antisymm (hx ▸ x.1.monotone (Fin.le_last _)) (x.1.monotone (Fin.zero_le _))
      have hy : ((lineSSet 2).map g x).1 (Fin.last k₂.unop.len) =
          ((lineSSet 2).map g x).1 0 := (hy_ord _).trans (hy_ord _).symm
      rw [ite_eq_left_iff.2 fun h ↦ absurd hx h, ite_eq_left_iff.2 fun h ↦ absurd hy h,
        hconst_map g]
    · have hsucc : (x.1 (Fin.last k₁.unop.len) : ℕ) = (x.1 0 : ℕ) + 1 := by
        have h1 : (x.1 0 : ℕ) < (x.1 (Fin.last k₁.unop.len) : ℕ) :=
          lt_of_le_of_ne (x.1.monotone (Fin.zero_le _)) (fun h ↦ hx (Fin.ext h.symm))
        have h2 := x.2
        omega
      let t : ZMod m := if (x.1 0 : ℕ) = 0 then r else s
      have hstep : ∀ i : Fin 2, g.unop ≫ lineNondegenHom x =
          SimplexCategory.const k₂.unop ⦋0⦌ 0 ≫ SimplexCategory.δ i →
          avgVertexSimplex m k₂.unop.len =
            ((avgDist1 m t).map ((deltaZMod m).map (lineNondegenHom x).op)).map
              ((deltaZMod m).map g) := fun i hfac ↦ by
        rw [StdSimplex.map_map, avgVertexSimplex, ← avgDist1_map_δ m t i, StdSimplex.map_map]
        refine congrArg (fun h ↦ (avgDist1 m t).map h) (funext fun z ↦ ?_)
        change ((deltaZMod m).δ i ≫ (deltaZMod m).map (SimplexCategory.const k₂.unop ⦋0⦌ 0).op) z =
          ((deltaZMod m).map (lineNondegenHom x).op ≫ (deltaZMod m).map g) z
        change ((deltaZMod m).map (SimplexCategory.const k₂.unop ⦋0⦌ 0 ≫
            SimplexCategory.δ i).op) z =
          ((deltaZMod m).map (g.unop ≫ lineNondegenHom x).op) z
        rw [hfac]
      rw [ite_eq_right_iff.2 fun h ↦ absurd h hx]
      by_cases h1 : ((lineSSet 2).map g x).1 (Fin.last k₂.unop.len) = x.1 0
      · have h0 : ((lineSSet 2).map g x).1 0 = x.1 0 :=
          le_antisymm (h1 ▸ x.1.monotone (g.unop.toOrderHom.monotone (Fin.le_last _)))
            (x.1.monotone (Fin.zero_le _))
        have hy : ((lineSSet 2).map g x).1 (Fin.last k₂.unop.len) =
            ((lineSSet 2).map g x).1 0 := h1.trans h0.symm
        rw [ite_eq_left_iff.2 fun h ↦ absurd hy h]
        refine hstep 1 (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))
        have hi : x.1 (g.unop.toOrderHom i) = x.1 0 :=
          le_antisymm (h1 ▸ x.1.monotone (g.unop.toOrderHom.monotone (Fin.le_last i)))
            (x.1.monotone (Fin.zero_le _))
        change (if x.1 (g.unop.toOrderHom i) = x.1 0 then 0 else 1) = (1 : Fin 2).succAbove 0
        rw [ite_eq_left_iff.2 fun h ↦ absurd hi h]
        rfl
      · by_cases h2 : ((lineSSet 2).map g x).1 0 ≠ x.1 0
        · have h0_val : (((lineSSet 2).map g x).1 0 : ℕ) = (x.1 0 : ℕ) + 1 := by
            have ha : (x.1 0 : ℕ) ≤ (((lineSSet 2).map g x).1 0 : ℕ) :=
              x.1.monotone (Fin.zero_le _)
            have hb : (((lineSSet 2).map g x).1 0 : ℕ) ≤ (x.1 (Fin.last k₁.unop.len) : ℕ) :=
              x.1.monotone (Fin.le_last _)
            have hc : (((lineSSet 2).map g x).1 0 : ℕ) ≠ (x.1 0 : ℕ) :=
              fun h ↦ h2 (Fin.ext h)
            omega
          have hl_val : (((lineSSet 2).map g x).1 (Fin.last k₂.unop.len) : ℕ) =
              (x.1 0 : ℕ) + 1 := by
            have ha : (((lineSSet 2).map g x).1 0 : ℕ) ≤
                (((lineSSet 2).map g x).1 (Fin.last k₂.unop.len) : ℕ) :=
              ((lineSSet 2).map g x).1.monotone (Fin.zero_le _)
            have hb : (((lineSSet 2).map g x).1 (Fin.last k₂.unop.len) : ℕ) ≤
                (x.1 (Fin.last k₁.unop.len) : ℕ) := x.1.monotone (Fin.le_last _)
            omega
          have hy : ((lineSSet 2).map g x).1 (Fin.last k₂.unop.len) =
              ((lineSSet 2).map g x).1 0 := Fin.ext (hl_val.trans h0_val.symm)
          rw [ite_eq_left_iff.2 fun h ↦ absurd hy h]
          refine hstep 0 (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ ?_)))
          have hi : x.1 (g.unop.toOrderHom i) ≠ x.1 0 := fun h ↦ by
            have hle : (((lineSSet 2).map g x).1 0 : ℕ) ≤ (x.1 (g.unop.toOrderHom i) : ℕ) :=
              x.1.monotone (g.unop.toOrderHom.monotone (Fin.zero_le i))
            have heq : (x.1 (g.unop.toOrderHom i) : ℕ) = (x.1 0 : ℕ) := congrArg Fin.val h
            omega
          change (if x.1 (g.unop.toOrderHom i) = x.1 0 then 0 else 1) = (0 : Fin 2).succAbove 0
          rw [ite_eq_right_iff.2 fun h ↦ absurd h hi]
          rfl
        · have h0 : ((lineSSet 2).map g x).1 0 = x.1 0 := not_not.1 h2
          have hy : ((lineSSet 2).map g x).1 (Fin.last k₂.unop.len) ≠
              ((lineSSet 2).map g x).1 0 := by rwa [h0]
          rw [ite_eq_right_iff.2 fun h ↦ absurd h hy, StdSimplex.map_map]
          have h0_nat : (((lineSSet 2).map g x).1 0 : ℕ) = (x.1 0 : ℕ) := congrArg Fin.val h0
          have hhom : lineNondegenHom ((lineSSet 2).map g x) = g.unop ≫ lineNondegenHom x :=
            SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
              rw [lineNondegenHom_apply]
              change (if ((lineSSet 2).map g x).1 i = ((lineSSet 2).map g x).1 0 then 0 else 1) =
                if x.1 (g.unop.toOrderHom i) = x.1 0 then 0 else 1
              have hval : ((lineSSet 2).map g x).1 i = x.1 (g.unop.toOrderHom i) := rfl
              rw [hval, h0]))
          have hfun : (deltaZMod m).map (lineNondegenHom ((lineSSet 2).map g x)).op =
              ((deltaZMod m).map g ∘ (deltaZMod m).map (lineNondegenHom x).op) := by
            rw [hhom, op_comp, Functor.map_comp]; rfl
          rw [h0_nat, hfun]; rfl

@[simp, grind =]
theorem avgLineDist_app_edge_zero (m : ℕ) [NeZero m] (r s : ZMod m) :
    (avgLineDist m r s).app (op ⦋1⦌) (lineEdge 2 0) = avgDist1 m r := by
  have hne : (lineEdge 2 0).1 (Fin.last 1) ≠ (lineEdge 2 0).1 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [Fin.last] at hv
  have hhom : lineNondegenHom (lineEdge 2 0) = 𝟙 ⦋1⦌ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
      rw [lineNondegenHom_apply]
      fin_cases i <;> simp))
  change avgLineDistApp m r s (lineEdge 2 0) = avgDist1 m r
  dsimp only [avgLineDistApp]
  rw [ite_eq_right_iff.2 fun h ↦ absurd h hne, lineEdge_val_zero]
  simp only [Fin.val_castSucc, Fin.val_zero, ↓reduceIte, hhom, op_id, (deltaZMod m).map_id]
  exact StdSimplex.map_id _

@[simp, grind =]
theorem avgLineDist_app_edge_one (m : ℕ) [NeZero m] (r s : ZMod m) :
    (avgLineDist m r s).app (op ⦋1⦌) (lineEdge 2 1) = avgDist1 m s := by
  have hne : (lineEdge 2 1).1 (Fin.last 1) ≠ (lineEdge 2 1).1 0 := fun h ↦ by
    have hv := congrArg Fin.val h
    simp [Fin.last] at hv
  have hhom : lineNondegenHom (lineEdge 2 1) = 𝟙 ⦋1⦌ :=
    SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ by
      rw [lineNondegenHom_apply]
      fin_cases i <;> simp))
  change avgLineDistApp m r s (lineEdge 2 1) = avgDist1 m s
  dsimp only [avgLineDistApp]
  rw [ite_eq_right_iff.2 fun h ↦ absurd h hne, lineEdge_val_zero]
  simp only [Fin.val_castSucc, Fin.val_one, one_ne_zero, ↓reduceIte, hhom, op_id,
    (deltaZMod m).map_id]
  exact StdSimplex.map_id _

theorem avgLineDist_eval_zero (m : ℕ) [NeZero m] (r s : ZMod m) :
    (avgLineDist m r s).eval (lineEdge 2 0) = avgDist1 m r := by
  rw [sDist.eval_apply, avgLineDist_app_edge_zero]

theorem avgLineDist_eval_one (m : ℕ) [NeZero m] (r s : ZMod m) :
    (avgLineDist m r s).eval (lineEdge 2 1) = avgDist1 m s := by
  rw [sDist.eval_apply, avgLineDist_app_edge_one]

/-! ### 2. Complete Collections of Average Distributions -/

/-- A family $q \colon \mathbb{Z}_m \to \mathrm{sDist}(L^{(2)}, \Delta_{\mathbb{Z}_m})$ is a
*complete collection of average distributions* if for each of the two edges
$\sigma_1, \sigma_2$ of $L^{(2)}$, $\{q^j_{\sigma_k} : j \in \mathbb{Z}_m\} =
\{I, S, \dots, S^{m-1}\}$. -/
def IsCompleteAvgCollection (m : ℕ) [NeZero m]
    (q : ZMod m → sDist (lineSSet 2) (deltaZMod m)) : Prop :=
  Set.range (fun j ↦ (q j).eval (lineEdge 2 0)) = Set.range (avgDist1 m) ∧
    Set.range (fun j ↦ (q j).eval (lineEdge 2 1)) = Set.range (avgDist1 m)

theorem isCompleteAvgCollection_def (m : ℕ) [NeZero m]
    (q : ZMod m → sDist (lineSSet 2) (deltaZMod m)) :
    IsCompleteAvgCollection m q =
      (Set.range (fun j ↦ (q j).eval (lineEdge 2 0)) = Set.range (avgDist1 m) ∧
        Set.range (fun j ↦ (q j).eval (lineEdge 2 1)) = Set.range (avgDist1 m)) := by rfl

theorem isCompleteAvgCollection_iff (m : ℕ) [NeZero m]
    (q : ZMod m → sDist (lineSSet 2) (deltaZMod m)) :
    IsCompleteAvgCollection m q ↔
      Set.range (fun j ↦ (q j).eval (lineEdge 2 0)) = Set.range (avgDist1 m) ∧
        Set.range (fun j ↦ (q j).eval (lineEdge 2 1)) = Set.range (avgDist1 m) := by rfl

/-- Any pair of permutations $f_0, f_1$ of $\mathbb{Z}_m$ defines a complete collection of
average distributions $j \mapsto \mathrm{avgLineDist}(f_0(j), f_1(j))$, accounting for all
$(m!)^2$ complete collections on $(L^{(2)}, \Delta_{\mathbb{Z}_m})$. -/
theorem isCompleteAvgCollection_avgLineDist (m : ℕ) [NeZero m]
    {f₀ f₁ : ZMod m → ZMod m} (hf₀ : Function.Bijective f₀) (hf₁ : Function.Bijective f₁) :
    IsCompleteAvgCollection m (fun j ↦ avgLineDist m (f₀ j) (f₁ j)) := by
  rw [isCompleteAvgCollection_iff]
  simp only [avgLineDist_eval_zero, avgLineDist_eval_one]
  exact ⟨hf₀.surjective.range_comp (avgDist1 m), hf₁.surjective.range_comp (avgDist1 m)⟩

/-- Canonical complete collection of average distributions, given by
$q^j_{\sigma_1} = q^j_{\sigma_2} = S^j$ for $j \in \mathbb{Z}_m$. -/
noncomputable def compAvgCollectionExam (m : ℕ) [NeZero m] (j : ZMod m) :
    sDist (lineSSet 2) (deltaZMod m) :=
  avgLineDist m j j

theorem isCompleteAvgCollection_compAvgCollectionExam (m : ℕ) [NeZero m] :
    IsCompleteAvgCollection m (compAvgCollectionExam m) :=
  isCompleteAvgCollection_avgLineDist m Function.bijective_id Function.bijective_id

/-! ### 3. General Uniqueness Lemma -/

/-- Simplicial map $\psi \colon L^{(2)} \to \Delta_{\mathbb{Z}_m}$ with $\psi_{\sigma_1} = (0, 0)$
and $\psi_{\sigma_2} = (0, 1)$. -/
def psiAvg (m : ℕ) : lineSSet 2 ⟶ deltaZMod m :=
  (lineDeltaHomEquiv 2 m).symm ![0, 0, 1]

theorem psiAvg_def (m : ℕ) :
    psiAvg m = (lineDeltaHomEquiv 2 m).symm ![0, 0, 1] := by rfl

@[simp, grind =]
theorem psiAvg_app_edge_zero (m : ℕ) :
    (psiAvg m).app (op ⦋1⦌) (lineEdge 2 0) = deltaZMod1 0 0 := by
  rw [psiAvg_def, lineDeltaHomEquiv_symm_app_edge]
  rfl

@[simp, grind =]
theorem psiAvg_app_edge_one (m : ℕ) :
    (psiAvg m).app (op ⦋1⦌) (lineEdge 2 1) = deltaZMod1 0 1 := by
  rw [psiAvg_def, lineDeltaHomEquiv_symm_app_edge]
  rfl

private lemma equiv_of_range_eq_avgDist1 {m : ℕ} [NeZero m]
    (g : ZMod m → StdSimplex ℝ ((deltaZMod m) _⦋1⦌))
    (hg : Set.range g = Set.range (avgDist1 m)) :
    ∃ π : ZMod m ≃ ZMod m, ∀ j : ZMod m, g j = avgDist1 m (π j) := by
  classical
  have hex : ∀ j : ZMod m, ∃ a : ZMod m, avgDist1 m a = g j := fun j ↦ by
    have hmem : g j ∈ Set.range (avgDist1 m) := hg ▸ Set.mem_range_self j
    exact hmem
  let f : ZMod m → ZMod m := fun j ↦ Classical.choose (hex j)
  have hf_eq : ∀ j : ZMod m, g j = avgDist1 m (f j) := fun j ↦
    (Classical.choose_spec (hex j)).symm
  have hf_surj : Function.Surjective f := fun a ↦ by
    have hmem : avgDist1 m a ∈ Set.range g := hg.symm ▸ Set.mem_range_self a
    rcases hmem with ⟨j, hj⟩
    exact ⟨j, avgDist1_injective m ((hf_eq j).symm.trans hj)⟩
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_surjective_and_card f).2 ⟨hf_surj, rfl⟩
  exact ⟨Equiv.ofBijective f hf_bij, hf_eq⟩

/-- Uniqueness of uniform weights in full generality for all $(m!)^2$ complete collections of
average distributions $\{q^j : j \in \mathbb{Z}_m\}$: if
$\sum_j \lambda_j q^j = \sum_j \mu_j (\psi \cdot q^j)$, then $\lambda_j = \mu_j = \frac{1}{m}$
for every $j \in \mathbb{Z}_m$. -/
theorem eq_uniform_of_iConvexComb_avg_eq_sMapAct (m : ℕ) [NeZero m]
    (q : ZMod m → sDist (lineSSet 2) (deltaZMod m))
    (hq : IsCompleteAvgCollection m q) (lam mu : StdSimplex ℝ (ZMod m))
    (heq : iConvexComb lam q = iConvexComb mu (fun j ↦ sMapAct (psiAvg m) (q j))) :
    ∀ j : ZMod m, lam.weights j = (m : ℝ)⁻¹ ∧ mu.weights j = (m : ℝ)⁻¹ := by
  classical
  rw [isCompleteAvgCollection_iff] at hq
  obtain ⟨π₀, hπ₀⟩ := equiv_of_range_eq_avgDist1 (fun j ↦ (q j).eval (lineEdge 2 0)) hq.1
  obtain ⟨π₁, hπ₁⟩ := equiv_of_range_eq_avgDist1 (fun j ↦ (q j).eval (lineEdge 2 1)) hq.2
  have hm_ne : (m : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne m))
  have hlhs_eval : ∀ (w : StdSimplex ℝ (ZMod m)) (k : Fin 2) (π : ZMod m ≃ ZMod m),
      (∀ j, (q j).eval (lineEdge 2 k) = avgDist1 m (π j)) →
      ∀ r : ZMod m,
        (iConvexComb w q).prob (lineEdge 2 k) (deltaZMod1 0 r) = w.weights (π.symm r) * (m : ℝ)⁻¹ :=
    fun w k π hπ r ↦ by
      rw [sDist.prob_iConvexComb, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
      have hterm : ∀ j : ZMod m, w.weights j * (q j).prob (lineEdge 2 k) (deltaZMod1 0 r) =
          if j = π.symm r then w.weights j * (m : ℝ)⁻¹ else 0 := fun j ↦ by
        rw [sDist.prob_def, ← sDist.eval_apply, hπ j, avgDist1_weights_apply, zero_add]
        by_cases hj : j = π.symm r
        · have hr : r = π j := by rw [hj, Equiv.apply_symm_apply]
          rw [ite_eq_left_iff.2 (fun h ↦ absurd hj h), ite_eq_left_iff.2 (fun h ↦ absurd hr h)]
        · have hr : r ≠ π j := fun h ↦ hj (by rw [h, Equiv.symm_apply_apply])
          rw [ite_eq_right_iff.2 (fun h ↦ absurd h hj),
            ite_eq_right_iff.2 (fun h ↦ absurd h hr), mul_zero]
      simp_rw [hterm]
      simp
  have hrhs_eval : ∀ (k : Fin 2) (π : ZMod m ≃ ZMod m),
      (∀ j, (q j).eval (lineEdge 2 k) = avgDist1 m (π j)) →
      ∀ a b r : ZMod m, (psiAvg m).app (op ⦋1⦌) (lineEdge 2 k) = deltaZMod1 a b →
        (iConvexComb mu (fun j ↦ sMapAct (psiAvg m) (q j))).prob (lineEdge 2 k) (deltaZMod1 0 r) =
          mu.weights (π.symm (r - b + a)) * (m : ℝ)⁻¹ :=
    fun k π hπ a b r hpsi ↦ by
      rw [sDist.prob_iConvexComb, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
      have hterm : ∀ j : ZMod m,
          mu.weights j * (sMapAct (psiAvg m) (q j)).prob (lineEdge 2 k) (deltaZMod1 0 r) =
          if j = π.symm (r - b + a) then mu.weights j * (m : ℝ)⁻¹ else 0 := fun j ↦ by
        rw [sMapAct_prob, hpsi, deltaZMod1_sub, sDist.prob_def, ← sDist.eval_apply, hπ j,
          avgDist1_weights_apply, zero_sub]
        have hiff : r - b = -a + π j ↔ j = π.symm (r - b + a) := by
          constructor <;> intro h
          · rw [← Equiv.symm_apply_apply π j]
            congr 1
            calc π j = (r - b) - (-a) := eq_sub_of_add_eq' h.symm
              _ = r - b + a := by ring
          · rw [h, Equiv.apply_symm_apply]
            ring
        by_cases hj : j = π.symm (r - b + a)
        · have hsub : r - b = -a + π j := hiff.2 hj
          rw [ite_eq_left_iff.2 (fun h ↦ absurd hj h), ite_eq_left_iff.2 (fun h ↦ absurd hsub h)]
        · have hsub : r - b ≠ -a + π j := fun h ↦ hj (hiff.1 h)
          rw [ite_eq_right_iff.2 (fun h ↦ absurd h hj),
            ite_eq_right_iff.2 (fun h ↦ absurd h hsub), mul_zero]
      simp_rw [hterm]
      simp
  have hlam_mu : ∀ j : ZMod m, lam.weights j = mu.weights j := fun j ↦ by
    have hprob := congrArg (fun d : sDist (lineSSet 2) (deltaZMod m) ↦
      d.prob (lineEdge 2 0) (deltaZMod1 0 (π₀ j))) heq
    rw [hlhs_eval lam 0 π₀ hπ₀ (π₀ j),
      hrhs_eval 0 π₀ hπ₀ 0 0 (π₀ j) (psiAvg_app_edge_zero m),
      sub_zero, add_zero, Equiv.symm_apply_apply] at hprob
    exact mul_right_cancel₀ hm_ne hprob
  have hstep : ∀ r : ZMod m, lam.weights (π₁.symm r) = lam.weights (π₁.symm (r - 1)) := fun r ↦ by
    have hprob := congrArg (fun d : sDist (lineSSet 2) (deltaZMod m) ↦
      d.prob (lineEdge 2 1) (deltaZMod1 0 r)) heq
    rw [hlhs_eval lam 1 π₁ hπ₁ r,
      hrhs_eval 1 π₁ hπ₁ 0 1 r (psiAvg_app_edge_one m), add_zero] at hprob
    exact (mul_right_cancel₀ hm_ne hprob).trans (hlam_mu _).symm
  have hnat : ∀ n : ℕ, lam.weights (π₁.symm (n : ZMod m)) = lam.weights (π₁.symm 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h' := hstep ((n : ZMod m) + 1)
      rw [add_sub_cancel_right] at h'
      push_cast
      exact h'.trans ih
  have hconst_r : ∀ r : ZMod m, lam.weights (π₁.symm r) = lam.weights (π₁.symm 0) := fun r ↦ by
    have h := hnat r.val
    rwa [ZMod.natCast_zmod_val] at h
  have hconst : ∀ j : ZMod m, lam.weights j = lam.weights (π₁.symm 0) := fun j ↦ by
    have h := hconst_r (π₁ j)
    rwa [Equiv.symm_apply_apply] at h
  have hsum : (m : ℝ) * lam.weights (π₁.symm 0) = 1 := by
    have htot := lam.total_of_fintype
    have hsum' : ∑ j : ZMod m, lam.weights j = ∑ _ : ZMod m, lam.weights (π₁.symm 0) :=
      Finset.sum_congr rfl fun j _ ↦ hconst j
    rw [hsum', Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at htot
    exact htot
  have hm_pos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne m)
  have hc : lam.weights (π₁.symm 0) = (m : ℝ)⁻¹ :=
    eq_inv_of_mul_eq_one_right hsum
  intro j
  have hj : lam.weights j = (m : ℝ)⁻¹ := (hconst j).trans hc
  exact ⟨hj, (hlam_mu j).symm.trans hj⟩

/-- `StdSimplex`-equality form of uniform-weight uniqueness for complete collections of average
distributions on $L^{(2)}$. -/
theorem eq_uniformStdSimplex_of_iConvexComb_avg_eq_sMapAct (m : ℕ) [NeZero m]
    (q : ZMod m → sDist (lineSSet 2) (deltaZMod m))
    (hq : IsCompleteAvgCollection m q) (lam mu : StdSimplex ℝ (ZMod m))
    (heq : iConvexComb lam q = iConvexComb mu (fun j ↦ sMapAct (psiAvg m) (q j))) :
    lam = uniformStdSimplex (ZMod m) ∧ mu = uniformStdSimplex (ZMod m) := by
  have h := eq_uniform_of_iConvexComb_avg_eq_sMapAct m q hq lam mu heq
  constructor <;> ext j <;> rw [uniformStdSimplex_weights_apply, ZMod.card]
  · exact (h j).1
  · exact (h j).2

/-! ### 4. Contextual Vertices on Suspensions -/

/-- The suspension distribution built from a family
$\{p^j : j \in \mathbb{Z}_m\}$ and a deterministic map $\psi \colon X \to \Delta_{\mathbb{Z}_m}$
satisfying $\frac{1}{m}\sum_j p^j = \psi \cdot (\frac{1}{m}\sum_j p^j)$. -/
noncomputable def suspAvgVertex {X : SSet.{0}} (hXconn : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (p : ZMod m → sDist X (deltaZMod m)) (ψ : X ⟶ deltaZMod m)
    (hbal : iConvexComb (uniformStdSimplex (ZMod m)) p =
      sMapAct ψ (iConvexComb (uniformStdSimplex (ZMod m)) p)) :
    sDist (suspSSet X) (deltaZMod m) :=
  suspMkComb hXconn m (uniformStdSimplex (ZMod m)) (uniformStdSimplex (ZMod m))
    p (fun j ↦ sMapAct ψ (p j)) (hbal.trans (sMapAct_iConvexComb ψ _ p))

theorem suspAvgVertex_def {X : SSet.{0}} (hXconn : IsConnectedSSet X)
    (m : ℕ) [NeZero m] (p : ZMod m → sDist X (deltaZMod m)) (ψ : X ⟶ deltaZMod m)
    (hbal : iConvexComb (uniformStdSimplex (ZMod m)) p =
      sMapAct ψ (iConvexComb (uniformStdSimplex (ZMod m)) p)) :
    suspAvgVertex hXconn m p ψ hbal =
      suspMkComb hXconn m (uniformStdSimplex (ZMod m)) (uniformStdSimplex (ZMod m))
        p (fun j ↦ sMapAct ψ (p j)) (hbal.trans (sMapAct_iConvexComb ψ _ p)) := by rfl

private lemma vsupp_singleton_of_isVertex {X : SSet.{0}} (hXfg : IsFinitelyGeneratedSSet X)
    (m : ℕ) [NeZero m] {q : sDist X (deltaZMod m)} (hq : IsVertex q) :
    Vsupp q = {q} := by
  ext r
  rw [mem_vsupp_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hle⟩ ↦ eq_of_isVertex_of_supportLe hXfg m hq hle,
    fun h ↦ by subst h; exact ⟨hq, SupportLe.refl _⟩⟩

private lemma exists_stdSimplex_iConvexComb_of_mem_convHull_range {A : Type*}
    [ConvexSpace ℝ A] {ι : Type*} (f : ι → A) {a : A} (ha : a ∈ convHull (Set.range f)) :
    ∃ w : StdSimplex ℝ ι, iConvexComb w f = a := by
  rw [mem_convHull_iff] at ha
  rcases ha with ⟨u, rfl⟩
  refine ⟨u.map (fun s ↦ Classical.choose s.2), ?_⟩
  rw [iConvexComb_map]
  exact iConvexComb_congr fun s _ ↦ Classical.choose_spec s.2

/-- Vertex characterization for `suspAvgVertex`: under restriction to a complete collection of
average distributions on $L^{(2)}$ and $\psi$-balance, `suspAvgVertex` is a vertex of
$\mathrm{sDist}(\Sigma X, \Delta_{\mathbb{Z}_m})$. -/
theorem isVertex_suspAvgVertex {X : SSet.{0}} (hXconn : IsConnectedSSet X)
    (hXfg : IsFinitelyGeneratedSSet X) (m : ℕ) [NeZero m]
    (p : ZMod m → sDist X (deltaZMod m)) (hp_vert : ∀ j : ZMod m, IsVertex (p j))
    (ιL : lineSSet 2 ⟶ X)
    (hcomp : IsCompleteAvgCollection m (fun j ↦ pullbackMeas ιL (deltaZMod m) (p j)))
    (ψ : X ⟶ deltaZMod m) (hψ_L : ιL ≫ ψ = psiAvg m)
    (hbal : iConvexComb (uniformStdSimplex (ZMod m)) p =
      sMapAct ψ (iConvexComb (uniformStdSimplex (ZMod m)) p)) :
    IsVertex (suspAvgVertex hXconn m p ψ hbal) := by
  let P := suspAvgVertex hXconn m p ψ hbal
  have hm_ne : (m : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.2 (NeZero.ne m))
  have hw_ne : ∀ j : ZMod m, (uniformStdSimplex (ZMod m)).weights j ≠ 0 := fun j ↦ by
    rw [uniformStdSimplex_weights_apply, ZMod.card]
    exact hm_ne
  have hvsupp_cone : ∀ (r : ZMod m → sDist X (deltaZMod m)) (hr : ∀ j, IsVertex (r j))
      (c : sDist (coneSSet X) (deltaZMod m)),
      (∀ j : ZMod m, (coneSDistEquiv X hXconn m c).comp j =
        PointedConvex.ofOption ((uniformStdSimplex (ZMod m)).weights j)
          ((uniformStdSimplex (ZMod m)).weights_nonneg j)
          ((uniformStdSimplex (ZMod m)).weights_apply_le_one j) (fun _ ↦ r j)) →
      Vsupp c = Set.range (fun j : ZMod m ↦ coneBeta X hXconn m j (r j)) := by
    intro r hr c hc
    rw [vsupp_cone_eq hXconn m c]
    ext v
    simp only [Set.mem_iUnion, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨j, hj, q, hq, rfl⟩
      have hget : ((coneSDistEquiv X hXconn m c).comp j).val.get hj = r j := by
        apply Option.some.inj
        rw [Option.some_get, hc j, PointedConvex.ofOption_val_of_ne_zero _ _ _ (hw_ne j)]
      rw [hget, vsupp_singleton_of_isVertex hXfg m (hr j), Set.mem_singleton_iff] at hq
      exact ⟨j, by rw [hq]⟩
    · rintro ⟨j, rfl⟩
      have hj : ((coneSDistEquiv X hXconn m c).comp j).val.isSome := by
        rw [hc j, PointedConvex.ofOption_val_of_ne_zero _ _ _ (hw_ne j)]
        rfl
      have hget : ((coneSDistEquiv X hXconn m c).comp j).val.get hj = r j := by
        apply Option.some.inj
        rw [Option.some_get, hc j, PointedConvex.ofOption_val_of_ne_zero _ _ _ (hw_ne j)]
      refine ⟨j, hj, r j, ?_, rfl⟩
      rw [hget, vsupp_singleton_of_isVertex hXfg m (hr j), Set.mem_singleton_iff]
  have hc_up : Vsupp (pullbackMeas (suspInl X) (deltaZMod m) P) =
      Set.range (fun j : ZMod m ↦ coneBeta X hXconn m j (p j)) := by
    refine hvsupp_cone p hp_vert _ fun j ↦ ?_
    rw [← suspConeInlProj_apply]
    exact suspConeInlProj_suspMkComb_comp hXconn m _ _ p (fun j ↦ sMapAct ψ (p j)) _ j
  have hc_down : Vsupp (pullbackMeas (suspInr X) (deltaZMod m) P) =
      Set.range (fun j : ZMod m ↦ coneBeta X hXconn m j (sMapAct ψ (p j))) := by
    refine hvsupp_cone (fun j ↦ sMapAct ψ (p j))
      (fun j ↦ (isVertex_sMapAct_iff ψ (p j)).2 (hp_vert j)) _ fun j ↦ ?_
    rw [← suspConeInrProj_apply]
    exact suspConeInrProj_suspMkComb_comp hXconn m _ _ p (fun j ↦ sMapAct ψ (p j)) _ j
  rw [isVertex_susp_iff_cone_unique hXfg m P]
  intro p' p'' hp' hp'' hbase
  rw [hc_up] at hp'
  rw [hc_down] at hp''
  obtain ⟨lam, rfl⟩ := exists_stdSimplex_iConvexComb_of_mem_convHull_range _ hp'
  obtain ⟨mu, rfl⟩ := exists_stdSimplex_iConvexComb_of_mem_convHull_range _ hp''
  have hup_base : pullbackMeas (coneIncl X) (deltaZMod m)
      (iConvexComb lam (fun j ↦ coneBeta X hXconn m j (p j))) = iConvexComb lam p := by
    rw [(pullbackMeas (coneIncl X) (deltaZMod m)).isAffineMap.map_iConvexComb]
    exact iConvexComb_congr fun j _ ↦ pullbackMeas_coneIncl_coneBeta X hXconn m j (p j)
  have hdown_base : pullbackMeas (coneIncl X) (deltaZMod m)
      (iConvexComb mu (fun j ↦ coneBeta X hXconn m j (sMapAct ψ (p j)))) =
      iConvexComb mu (fun j ↦ sMapAct ψ (p j)) := by
    rw [(pullbackMeas (coneIncl X) (deltaZMod m)).isAffineMap.map_iConvexComb]
    exact iConvexComb_congr fun j _ ↦
      pullbackMeas_coneIncl_coneBeta X hXconn m j (sMapAct ψ (p j))
  rw [hup_base, hdown_base] at hbase
  have hL : iConvexComb lam (fun j ↦ pullbackMeas ιL (deltaZMod m) (p j)) =
      iConvexComb mu (fun j ↦ sMapAct (psiAvg m) (pullbackMeas ιL (deltaZMod m) (p j))) := by
    have hcongr := congrArg (pullbackMeas ιL (deltaZMod m)) hbase
    rw [(pullbackMeas ιL (deltaZMod m)).isAffineMap.map_iConvexComb,
      (pullbackMeas ιL (deltaZMod m)).isAffineMap.map_iConvexComb] at hcongr
    refine hcongr.trans (iConvexComb_congr fun j _ ↦ ?_)
    dsimp only [Function.comp_apply]
    rw [pullbackMeas_sMapAct, hψ_L]
  obtain ⟨hlam, hmu⟩ := eq_uniformStdSimplex_of_iConvexComb_avg_eq_sMapAct m _ hcomp lam mu hL
  rw [hlam, hmu]
  refine ⟨?_, ?_⟩
  · change _ = pullbackMeas (suspInl X) (deltaZMod m)
      (suspMkComb hXconn m _ _ p (fun j ↦ sMapAct ψ (p j)) _)
    rw [pullbackMeas_suspInl_suspMkComb]
  · change _ = pullbackMeas (suspInr X) (deltaZMod m)
      (suspMkComb hXconn m _ _ p (fun j ↦ sMapAct ψ (p j)) _)
    rw [pullbackMeas_suspInr_suspMkComb]

/-- Contextuality of `suspAvgVertex`: for $m \ge 2$, `suspAvgVertex` is contextual. -/
theorem isContextual_suspAvgVertex {X : SSet.{0}} (hXconn : IsConnectedSSet X)
    (hXfg : IsFinitelyGeneratedSSet X) {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (p : ZMod m → sDist X (deltaZMod m)) (hp_vert : ∀ j : ZMod m, IsVertex (p j))
    (ιL : lineSSet 2 ⟶ X)
    (hcomp : IsCompleteAvgCollection m (fun j ↦ pullbackMeas ιL (deltaZMod m) (p j)))
    (ψ : X ⟶ deltaZMod m) (hψ_L : ιL ≫ ψ = psiAvg m)
    (hbal : iConvexComb (uniformStdSimplex (ZMod m)) p =
      sMapAct ψ (iConvexComb (uniformStdSimplex (ZMod m)) p)) :
    IsContextual (suspAvgVertex hXconn m p ψ hbal) :=
  isContextual_of_isVertex_suspMkComb_uniform hXconn hm _ p _ _
    (isVertex_suspAvgVertex hXconn hXfg m p hp_vert ιL hcomp ψ hψ_L hbal)

/-- Combined contextual-vertex theorem for `suspAvgVertex`: for $m \ge 2$, `suspAvgVertex` is a
contextual vertex in $\mathrm{sDist}(\Sigma X, \Delta_{\mathbb{Z}_m})$. -/
theorem isContextual_and_isVertex_suspAvgVertex {X : SSet.{0}} (hXconn : IsConnectedSSet X)
    (hXfg : IsFinitelyGeneratedSSet X) {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (p : ZMod m → sDist X (deltaZMod m)) (hp_vert : ∀ j : ZMod m, IsVertex (p j))
    (ιL : lineSSet 2 ⟶ X)
    (hcomp : IsCompleteAvgCollection m (fun j ↦ pullbackMeas ιL (deltaZMod m) (p j)))
    (ψ : X ⟶ deltaZMod m) (hψ_L : ιL ≫ ψ = psiAvg m)
    (hbal : iConvexComb (uniformStdSimplex (ZMod m)) p =
      sMapAct ψ (iConvexComb (uniformStdSimplex (ZMod m)) p)) :
    IsContextual (suspAvgVertex hXconn m p ψ hbal) ∧
      IsVertex (suspAvgVertex hXconn m p ψ hbal) :=
  ⟨isContextual_suspAvgVertex hXconn hXfg hm p hp_vert ιL hcomp ψ hψ_L hbal,
   isVertex_suspAvgVertex hXconn hXfg m p hp_vert ιL hcomp ψ hψ_L hbal⟩

/-! ### 5. CHSH / Barrett et al. Equation (28) Contextual Vertex -/

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod4_cases (e : ZMod 4) : e = 0 ∨ e = 1 ∨ e = 2 ∨ e = 3 := by
  fin_cases e
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma isVertex_chshEdgeDist_of_odd (f : ZMod 4 → Bool)
    (hodd : xor (xor (f 0) (f 1)) (xor (f 2) (f 3)) = true) :
    IsVertex (chshEdgeDist f) := by
  rw [isVertex_iff]
  intro b c t ht0 ht1 hcomb
  have hzero : ∀ (d : sDist chshSSet (deltaZMod 2)),
      (∀ e a₁ a₂, (chshEdgeDist f).prob (chshEdge e) (deltaZMod1 a₁ a₂) = 0 →
        d.prob (chshEdge e) (deltaZMod1 a₁ a₂) = 0) → d = chshEdgeDist f := fun d hd ↦ by
    have hstep : ∀ e : ZMod 4, d.prob (chshVertex (e + 1)) (deltaZMod0 0) =
        if f e then 1 - d.prob (chshVertex e) (deltaZMod0 0)
        else d.prob (chshVertex e) (deltaZMod0 0) := fun e ↦ by
      have hm0 := chsh_prob_δ_zero d e 0; have hm1 := chsh_prob_δ_one d e 0
      rw [chshEdge_δ_zero] at hm0; rw [chshEdge_δ_one] at hm1
      have htot := chsh_edge_prob_sum d e
      cases hfe : f e
      · have := hd e 0 1 (by simp [hfe]); have := hd e 1 0 (by simp [hfe])
        simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      · have := hd e 0 0 (by simp [hfe])
        have := hd e 1 1 (by simp [hfe, show (1 : ZMod 2) + 1 ≠ 1 by decide])
        simp only [↓reduceIte]; linarith
    have h0 := hstep 0; have h1 := hstep 1; have h2 := hstep 2; have h3 := hstep 3
    rw [zero_add] at h0; rw [show (1 : ZMod 4) + 1 = 2 by decide] at h1
    rw [show (2 : ZMod 4) + 1 = 3 by decide] at h2; rw [show (3 : ZMod 4) + 1 = 0 by decide] at h3
    have hv0 : d.prob (chshVertex 0) (deltaZMod0 0) = 1 / 2 := by
      cases hf0 : f 0 <;> cases hf1 : f 1 <;> cases hf2 : f 2 <;> cases hf3 : f 3 <;>
        simp [hf0, hf1, hf2, hf3] at hodd h0 h1 h2 h3 <;> linarith
    have hv : ∀ e : ZMod 4, d.prob (chshVertex e) (deltaZMod0 0) = 1 / 2 := fun e ↦ by
      rcases zmod4_cases e with rfl | rfl | rfl | rfl
      · exact hv0
      · rw [h0, hv0]; cases f 0 <;> norm_num
      · rw [h1, h0, hv0]; cases f 0 <;> cases f 1 <;> norm_num
      · rw [h2, h1, h0, hv0]; cases f 0 <;> cases f 1 <;> cases f 2 <;> norm_num
    apply sDist_chsh_ext_edge
    intro e; ext y; rw [deltaZMod1_eta y]
    have hve := hv e
    have hm1 := chsh_prob_δ_one d e 0; rw [chshEdge_δ_one] at hm1
    have hm0 := chsh_prob_δ_zero d e 0; rw [chshEdge_δ_zero, hv (e + 1)] at hm0
    have htot := chsh_edge_prob_sum d e; have htot' := chsh_edge_prob_sum (chshEdgeDist f) e
    have heq : ∀ a b : ZMod 2, d.prob (chshEdge e) (deltaZMod1 a b) =
        (chshEdgeDist f).prob (chshEdge e) (deltaZMod1 a b) := fun a b ↦ by
      have h00 : d.prob (chshEdge e) (deltaZMod1 0 0) =
          (chshEdgeDist f).prob (chshEdge e) (deltaZMod1 0 0) := by
        cases hfe : f e
        · have := hd e 0 1 (by simp [hfe]); simp [hfe]; linarith
        · have := hd e 0 0 (by simp [hfe]); simp [hfe, this]
      have h01 : d.prob (chshEdge e) (deltaZMod1 0 1) =
          (chshEdgeDist f).prob (chshEdge e) (deltaZMod1 0 1) := by
        cases hfe : f e
        · have := hd e 0 1 (by simp [hfe]); simp [hfe, this]
        · have := hd e 0 0 (by simp [hfe]); simp [hfe]; linarith
      have h10 : d.prob (chshEdge e) (deltaZMod1 1 0) =
          (chshEdgeDist f).prob (chshEdge e) (deltaZMod1 1 0) := by
        cases hfe : f e
        · have := hd e 1 0 (by simp [hfe]); simp [hfe, this]
        · have := hd e 0 0 (by simp [hfe]); simp [hfe]; linarith
      rcases zmod2_eq_zero_or_one a with rfl | rfl <;>
        rcases zmod2_eq_zero_or_one b with rfl | rfl
      · exact h00
      · exact h01
      · exact h10
      · linarith
    simpa [sDist.prob_def] using heq (y 0) (y 1)
  have hbc : ∀ e a₁ a₂, (chshEdgeDist f).prob (chshEdge e) (deltaZMod1 a₁ a₂) = 0 →
      b.prob (chshEdge e) (deltaZMod1 a₁ a₂) = 0 ∧ c.prob (chshEdge e) (deltaZMod1 a₁ a₂) = 0 :=
    fun e a₁ a₂ hp0 ↦ by
      have hprob := congrArg (fun d : sDist chshSSet (deltaZMod 2) ↦
        d.prob (chshEdge e) (deltaZMod1 a₁ a₂)) hcomb
      rw [sDist.prob_convexCombPair, hp0] at hprob
      have := b.prob_nonneg (chshEdge e) (deltaZMod1 a₁ a₂)
      have := c.prob_nonneg (chshEdge e) (deltaZMod1 a₁ a₂)
      exact ⟨by nlinarith, by nlinarith⟩
  exact (hzero b fun e a₁ a₂ h ↦ (hbc e a₁ a₂ h).1).trans
    (hzero c fun e a₁ a₂ h ↦ (hbc e a₁ a₂ h).2).symm

/-- First PR box $p^0$ on the CHSH scenario: $p_+$ on $\sigma_1, \sigma_2, \sigma_4$
($e = 0, 1, 3$) and $p_-$ on $\sigma_3$ ($e = 2$). -/
noncomputable def chshAvgP0 : sDist chshSSet (deltaZMod 2) :=
  chshEdgeDist (fun e : ZMod 4 ↦ decide (e = 2))

/-- Second PR box $p^1$ on the CHSH scenario: $p_-$ on $\sigma_1, \sigma_2, \sigma_4$
($e = 0, 1, 3$) and $p_+$ on $\sigma_3$ ($e = 2$). -/
noncomputable def chshAvgP1 : sDist chshSSet (deltaZMod 2) :=
  chshEdgeDist (fun e : ZMod 4 ↦ decide (e ≠ 2))

/-- The pair of PR boxes $\{p^0, p^1\}$ on the CHSH scenario $(C_4, \Delta_{\mathbb{Z}_2})$. -/
noncomputable def chshAvgP (j : ZMod 2) : sDist chshSSet (deltaZMod 2) :=
  if j = 0 then chshAvgP0 else chshAvgP1

theorem chshAvgP_zero : chshAvgP 0 = chshAvgP0 := by
  simp [chshAvgP]

theorem chshAvgP_one : chshAvgP 1 = chshAvgP1 := by
  simp [chshAvgP]

@[simp, grind =]
theorem chshAvgP_app_edge (j : ZMod 2) (e : ZMod 4) :
    (chshAvgP j).app (op ⦋1⦌) (chshEdge e) =
      if (j = 0 ∧ e ≠ 2) ∨ (j = 1 ∧ e = 2) then pPlus else pMinus := by
  rcases zmod2_eq_zero_or_one j with rfl | rfl <;>
    rcases zmod4_cases e with rfl | rfl | rfl | rfl <;>
    simp [chshAvgP, chshAvgP0, chshAvgP1]

theorem isVertex_chshAvgP (j : ZMod 2) : IsVertex (chshAvgP j) := by
  rcases zmod2_eq_zero_or_one j with rfl | rfl
  · rw [chshAvgP_zero, chshAvgP0]
    exact isVertex_chshEdgeDist_of_odd _ (by decide)
  · rw [chshAvgP_one, chshAvgP1]
    exact isVertex_chshEdgeDist_of_odd _ (by decide)

/-- The simplicial map $\psi \colon C_4 \to \Delta_{\mathbb{Z}_2}$ on the CHSH scenario with
$\psi_{\sigma_1} = (0, 0)$, $\psi_{\sigma_2} = (0, 1)$, $\psi_{\sigma_3} = (1, 1)$, and
$\psi_{\sigma_4} = (1, 0)$. -/
def chshAvgActPsi : chshSSet ⟶ deltaZMod 2 :=
  (chshDeltaHomEquiv 2).symm (fun e : ZMod 4 ↦ if e.val < 2 then 0 else 1)

theorem chshAvgActPsi_app_edges :
    chshAvgActPsi.app (op ⦋1⦌) chshσ₁ = deltaZMod1 0 0 ∧
      chshAvgActPsi.app (op ⦋1⦌) chshσ₂ = deltaZMod1 0 1 ∧
      chshAvgActPsi.app (op ⦋1⦌) chshσ₃ = deltaZMod1 1 1 ∧
      chshAvgActPsi.app (op ⦋1⦌) chshσ₄ = deltaZMod1 1 0 := by
  rw [chshσ₁_def, chshσ₂_def, chshσ₃_def, chshσ₄_def]
  simp only [chshAvgActPsi, chshDeltaHomEquiv_symm_app_edge]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

/-- Restricting `chshAvgActPsi` along the canonical sub-line $L^{(2)} \hookrightarrow C_4$
recovers `psiAvg 2`. -/
theorem chshLine2Incl_comp_chshAvgActPsi :
    chshLine2Incl ≫ chshAvgActPsi = psiAvg 2 := by
  apply (lineDeltaHomEquiv 2 2).injective
  ext v
  rw [psiAvg_def, Equiv.apply_symm_apply, lineDeltaHomEquiv_apply, NatTrans.comp_app,
    ConcreteCategory.comp_apply, chshLine2Incl_vertex,
    ← chshDeltaHomEquiv_apply 2 chshAvgActPsi (v.val : ZMod 4),
    chshAvgActPsi, Equiv.apply_symm_apply]
  fin_cases v <;> decide

/-- Restricting $\{p^0, p^1\}$ to $L^{(2)} \subseteq C_4$ gives a complete collection of average
distributions. -/
theorem isCompleteAvgCollection_chshAvgP :
    IsCompleteAvgCollection 2 (fun j ↦ pullbackMeas chshLine2Incl (deltaZMod 2) (chshAvgP j)) := by
  have heval : ∀ (k : Fin 2) (j : ZMod 2),
      (pullbackMeas chshLine2Incl (deltaZMod 2) (chshAvgP j)).eval (lineEdge 2 k) =
        avgDist1 2 j := fun k j ↦ by
    rw [sDist.eval_apply, pullbackMeas_apply, NatTrans.comp_app, ConcreteCategory.comp_apply,
      chshLine2Incl_edge, chshAvgP_app_edge]
    have hp_plus : pPlus = avgDist1 2 0 := by
      rw [pPlus_eq_map_avgId, avgId_def, avgDist1_def]
    have hp_minus : pMinus = avgDist1 2 1 := by
      rw [pMinus_eq_map_avgShift, avgShift_def, avgDist1_def]
    fin_cases k <;> rcases zmod2_eq_zero_or_one j with rfl | rfl <;>
      simp [hp_plus, hp_minus, show (0 : ZMod 4) ≠ 2 by decide,
        show (1 : ZMod 4) ≠ 2 by decide, show (0 : ZMod 2) ≠ 1 by decide]
  rw [isCompleteAvgCollection_iff]
  constructor <;>
  · ext d
    simp only [Set.mem_range, heval 0, heval 1]

private lemma pPlus_add_pMinus_half (y : (deltaZMod 2) _⦋1⦌) :
    (1 / 2 : ℝ) * pPlus.weights y + (1 / 2 : ℝ) * pMinus.weights y = 1 / 4 := by
  rw [deltaZMod1_eta y, pPlus_weights, pMinus_weights]
  rcases zmod2_eq_zero_or_one (y 0) with h0 | h0 <;>
    rcases zmod2_eq_zero_or_one (y 1) with h1 | h1 <;>
    simp [h0, h1, show (1 : ZMod 2) + 1 = 0 by decide] <;> norm_num

/-- On every edge $\sigma_e$ of the CHSH scenario, the midpoint $\frac{1}{2} p^0 + \frac{1}{2} p^1$
is the uniform distribution on $(\Delta_{\mathbb{Z}_2})_1$. -/
theorem chshAvgMix_app_edge_eq_uniform (e : ZMod 4) :
    (iConvexComb (uniformStdSimplex (ZMod 2)) chshAvgP).app (op ⦋1⦌) (chshEdge e) =
      uniformStdSimplex ((deltaZMod 2) _⦋1⦌) := by
  ext y
  rw [← sDist.prob_def, sDist.prob_iConvexComb, Finsupp.sum_fintype _ _ (fun _ ↦ zero_mul _)]
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact zmod2_eq_zero_or_one j
  rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
  simp only [uniformStdSimplex_weights_apply, ZMod.card, Nat.cast_ofNat, sDist.prob_def]
  rw [chshAvgP_app_edge, chshAvgP_app_edge]
  have hcard : Fintype.card ((deltaZMod 2) _⦋1⦌) = 4 := by
    change Fintype.card (Fin 2 → ZMod 2) = 4
    simp
  rw [hcard]
  norm_num only
  rcases zmod4_cases e with rfl | rfl | rfl | rfl <;>
    simp only [true_and, false_and, ↓reduceIte, ne_eq, or_false, or_true,
      show (0 : ZMod 4) ≠ 2 by decide, show (1 : ZMod 4) ≠ 2 by decide,
      show (3 : ZMod 4) ≠ 2 by decide, show (0 : ZMod 2) ≠ 1 by decide,
      show (1 : ZMod 2) ≠ 0 by decide]
  · exact pPlus_add_pMinus_half y
  · exact pPlus_add_pMinus_half y
  · rw [add_comm]; exact pPlus_add_pMinus_half y
  · exact pPlus_add_pMinus_half y

/-- On every edge $\sigma_e$ of the CHSH scenario,
$\psi \cdot (\frac{1}{2} p^0 + \frac{1}{2} p^1)$ is also uniform. -/
theorem sMapAct_chshAvgMix_app_edge_eq_uniform (e : ZMod 4) :
    (sMapAct chshAvgActPsi (iConvexComb (uniformStdSimplex (ZMod 2)) chshAvgP)).app
        (op ⦋1⦌) (chshEdge e) =
      uniformStdSimplex ((deltaZMod 2) _⦋1⦌) := by
  ext y
  rw [← sDist.prob_def, sMapAct_prob, sDist.prob_def, chshAvgMix_app_edge_eq_uniform e,
    uniformStdSimplex_weights_apply, uniformStdSimplex_weights_apply]

/-- The balance condition $\frac{1}{2} p^0 + \frac{1}{2} p^1 =
\psi \cdot (\frac{1}{2} p^0 + \frac{1}{2} p^1)$ holds on $(X, \Delta_{\mathbb{Z}_2})$. -/
theorem chshAvgMix_eq_sMapAct :
    iConvexComb (uniformStdSimplex (ZMod 2)) chshAvgP =
      sMapAct chshAvgActPsi (iConvexComb (uniformStdSimplex (ZMod 2)) chshAvgP) := by
  apply sDist_chsh_ext_edge
  intro e
  rw [chshAvgMix_app_edge_eq_uniform e, sMapAct_chshAvgMix_app_edge_eq_uniform e]

/-- Contextual vertex in $\mathrm{sDist}(\Sigma C_4, \Delta_{\mathbb{Z}_2})$ on the suspended
CHSH scenario, matching the PR-box-averaged extremal box of Barrett et al. -/
noncomputable def chshBarrettEq28 : sDist (suspSSet chshSSet) (deltaZMod 2) :=
  suspAvgVertex isConnectedSSet_chshSSet 2 chshAvgP chshAvgActPsi chshAvgMix_eq_sMapAct

theorem chshBarrettEq28_def :
    chshBarrettEq28 =
      suspAvgVertex isConnectedSSet_chshSSet 2 chshAvgP chshAvgActPsi chshAvgMix_eq_sMapAct := by
  rfl

/-- `chshBarrettEq28` is a vertex of $\mathrm{sDist}(\Sigma X, \Delta_{\mathbb{Z}_2})$. -/
theorem isVertex_chshBarrettEq28 : IsVertex chshBarrettEq28 :=
  isVertex_suspAvgVertex isConnectedSSet_chshSSet isFinitelyGeneratedSSet_chshSSet 2 chshAvgP
    isVertex_chshAvgP chshLine2Incl isCompleteAvgCollection_chshAvgP chshAvgActPsi
    chshLine2Incl_comp_chshAvgActPsi chshAvgMix_eq_sMapAct

/-- `chshBarrettEq28` is contextual on $(\Sigma X, \Delta_{\mathbb{Z}_2})$. -/
theorem isContextual_chshBarrettEq28 : IsContextual chshBarrettEq28 :=
  isContextual_suspAvgVertex isConnectedSSet_chshSSet isFinitelyGeneratedSSet_chshSSet (by decide)
    chshAvgP isVertex_chshAvgP chshLine2Incl isCompleteAvgCollection_chshAvgP chshAvgActPsi
    chshLine2Incl_comp_chshAvgActPsi chshAvgMix_eq_sMapAct

/-- The suspended CHSH distribution `chshBarrettEq28` is a contextual vertex. -/
theorem isContextual_and_isVertex_chshBarrettEq28 :
    IsContextual chshBarrettEq28 ∧ IsVertex chshBarrettEq28 :=
  ⟨isContextual_chshBarrettEq28, isVertex_chshBarrettEq28⟩

end Papers.arxiv_2412_10963
