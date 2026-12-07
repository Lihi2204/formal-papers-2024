module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco N. F. Q. Simoes, Mehdi Dastani,
   Thijs van Ommen, "Fundamental Properties of Causal Entropy and Information Gain",
   arXiv:2402.01341 (v2), https://arxiv.org/abs/2402.01341. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import PaperLib.Statistics.Causal.DSeparation

/-!
# Finite Discrete Structural Causal Models and Interventions

Finite discrete structural causal models (`DiscreteSCM`) over `Digraph V` with `Digraph.IsAcyclic`,
well-founded structural evaluation `eval`, entailed joint and marginal distributions, general,
atomic, and stochastic interventions, and total causal effect (`HasTotalCausalEffect`).

## Main declarations
- `Papers.arxiv_2402_01341.DiscreteSCM`
- `Papers.arxiv_2402_01341.DiscreteSCM.wellFounded_adj`
- `Papers.arxiv_2402_01341.DiscreteSCM.eval`
- `Papers.arxiv_2402_01341.DiscreteSCM.eval_eq`
- `Papers.arxiv_2402_01341.DiscreteSCM.eq_eval_of_forall_eq`
- `Papers.arxiv_2402_01341.DiscreteSCM.nonempty_val`
- `Papers.arxiv_2402_01341.DiscreteSCM.entailedJointPMF`
- `Papers.arxiv_2402_01341.DiscreteSCM.entailedMapPMF`
- `Papers.arxiv_2402_01341.DiscreteSCM.entailedVarPMF`
- `Papers.arxiv_2402_01341.DiscreteSCM.entailedTuplePMF`
- `Papers.arxiv_2402_01341.DiscreteSCM.interveneGraph`
- `Papers.arxiv_2402_01341.DiscreteSCM.interveneNoiseType`
- `Papers.arxiv_2402_01341.DiscreteSCM.intervene`
- `Papers.arxiv_2402_01341.DiscreteSCM.stochasticIntervene`
- `Papers.arxiv_2402_01341.DiscreteSCM.atomicIntervene`
- `Papers.arxiv_2402_01341.DiscreteSCM.stochasticIntervene_map_eq_sum`
- `Papers.arxiv_2402_01341.DiscreteSCM.stochasticIntervene_joint_decomp`
- `Papers.arxiv_2402_01341.DiscreteSCM.stochasticIntervene_var_self`
- `Papers.arxiv_2402_01341.DiscreteSCM.atomicIntervene_var_self`
- `Papers.arxiv_2402_01341.DiscreteSCM.atomicIntervene_entailedMapPMF_eq`
- `Papers.arxiv_2402_01341.DiscreteSCM.HasTotalCausalEffect`
- `Papers.arxiv_2402_01341.DiscreteSCM.not_hasTotalCausalEffect_of_not_reachable`

## Source correspondence
`clear24_article.tex` (`arXiv:2402.01341v2`, Appendix A):
- `def:scm` (L767): `DiscreteSCM`.
- Entailed distribution (L789): `eval`, `eval_eq`, `eq_eval_of_forall_eq`, `entailedJointPMF`,
  `entailedMapPMF`, `entailedVarPMF`, `entailedTuplePMF`.
- General, atomic, and stochastic interventions (L807, L847, L860): `intervene`,
  `atomicIntervene`, `stochasticIntervene`.
- Total causal effect (L873) and no-effect criterion (L545): `HasTotalCausalEffect`,
  `not_hasTotalCausalEffect_of_not_reachable`.

## Formalization Notes
None in this module.
-/

namespace Papers.arxiv_2402_01341

open Function Relation

section DiscreteSCM

universe u v

/-- A finite discrete structural causal model (SCM) `C = (X, N, S, p_N)` (Definition in
Appendix A): endogenous variables `V` with finite ranges `α v`, exogenous noise variables with
finite ranges `β v`, structural assignments `f_v(pa_v, n_v)` whose parent graph `graph` is an
acyclic digraph (`Digraph.IsAcyclic`), and independent exogenous noise distributions `noise v`. -/
@[ext]
public structure DiscreteSCM (V : Type u) [Fintype V]
    (α : V → Type v) [∀ v, Fintype (α v)]
    (β : V → Type v) [∀ v, Fintype (β v)] where
  /-- The causal DAG `G^C` over endogenous variables `V`. -/
  graph : Digraph V
  /-- Acyclicity of `graph`. -/
  acyclic : graph.IsAcyclic
  /-- Structural assignments `f_v(pa_v, n_v)`. -/
  structuralAssign : ∀ v : V, (∀ u : graph.inNeighborSet v, α u.1) → β v → α v
  /-- Independent marginal noise distributions `p_{N_v}`. -/
  noise : ∀ v : V, PMF (β v)

namespace DiscreteSCM

@[expose] public section

section EvaluationAndEntailed

variable {V : Type u} [Fintype V] {α : V → Type v} [∀ v, Fintype (α v)]
  {β : V → Type v} [∀ v, Fintype (β v)]

/-- The adjacency relation `scm.graph.Adj` is well-founded by acyclicity and finiteness of `V`. -/
theorem wellFounded_adj (scm : DiscreteSCM V α β) : WellFounded scm.graph.Adj := by
  have _ : IsTrans V (TransGen scm.graph.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
  have _ : Std.Irrefl (TransGen scm.graph.Adj) := ⟨scm.acyclic⟩
  exact Subrelation.wf TransGen.single (Finite.wellFounded_of_trans_of_irrefl _)

/-- Unique endogenous configuration evaluated recursively along `scm.graph` from exogenous noise
`n : ∀ v, β v`. -/
noncomputable def eval (scm : DiscreteSCM V α β) (n : ∀ v, β v) : ∀ v, α v :=
  scm.wellFounded_adj.fix fun v ih ↦
    scm.structuralAssign v (fun u ↦ ih u.1 (Digraph.mem_inNeighborSet_iff.mp u.2)) (n v)

lemma eval_def (scm : DiscreteSCM V α β) (n : ∀ v, β v) :
    scm.eval n = scm.wellFounded_adj.fix fun v ih ↦
      scm.structuralAssign v (fun u ↦ ih u.1 (Digraph.mem_inNeighborSet_iff.mp u.2)) (n v) :=
  rfl

/-- Structural equation satisfied by `scm.eval n`. -/
theorem eval_eq (scm : DiscreteSCM V α β) (n : ∀ v, β v) (v : V) :
    scm.eval n v = scm.structuralAssign v (fun u ↦ scm.eval n u.1) (n v) :=
  WellFounded.fix_eq scm.wellFounded_adj
    (fun v ih ↦ scm.structuralAssign v (fun u ↦ ih u.1 (Digraph.mem_inNeighborSet_iff.mp u.2))
      (n v)) v

/-- Uniqueness of the structural-equation solution (Entailed distribution definition, App. A). -/
theorem eq_eval_of_forall_eq (scm : DiscreteSCM V α β) (n : ∀ v, β v)
    (x : ∀ v, α v) (hx : ∀ v : V, x v = scm.structuralAssign v (fun u ↦ x u.1) (n v)) :
    x = scm.eval n := by
  funext v
  induction v using scm.wellFounded_adj.induction with
  | h v ih =>
    rw [hx v, eval_eq]
    congr 1
    funext u
    exact ih u.1 (Digraph.mem_inNeighborSet_iff.mp u.2)

/-- Every endogenous range `α v` is nonempty (witnessed by evaluating a support noise element). -/
theorem nonempty_val (scm : DiscreteSCM V α β) (v : V) : Nonempty (α v) :=
  ⟨scm.eval (fun w ↦ (scm.noise w).support_nonempty.some) v⟩

/-- Entailed joint distribution `p^C` on `∀ v, α v` as pushforward of `PMF.pi scm.noise`. -/
noncomputable def entailedJointPMF (scm : DiscreteSCM V α β) : PMF (∀ v, α v) :=
  (PMF.pi scm.noise).map scm.eval

lemma entailedJointPMF_def (scm : DiscreteSCM V α β) :
    scm.entailedJointPMF = (PMF.pi scm.noise).map scm.eval :=
  rfl

/-- Entailed marginal PMF of any observable `f : (∀ v, α v) → γ`. -/
noncomputable def entailedMapPMF (scm : DiscreteSCM V α β) {γ : Type*} (f : (∀ v, α v) → γ) :
    PMF γ :=
  scm.entailedJointPMF.map f

lemma entailedMapPMF_def (scm : DiscreteSCM V α β) {γ : Type*} (f : (∀ v, α v) → γ) :
    scm.entailedMapPMF f = scm.entailedJointPMF.map f :=
  rfl

/-- Entailed marginal distribution `p^C_v` of a single endogenous variable `v : V`. -/
noncomputable def entailedVarPMF (scm : DiscreteSCM V α β) (v : V) : PMF (α v) :=
  scm.entailedMapPMF (fun x ↦ x v)

lemma entailedVarPMF_def (scm : DiscreteSCM V α β) (v : V) :
    scm.entailedVarPMF v = scm.entailedMapPMF (fun x ↦ x v) :=
  rfl

/-- Entailed marginal distribution `p^C_Y` of a random vector `Y : Fin k → V` of endogenous
variables. -/
noncomputable def entailedTuplePMF (scm : DiscreteSCM V α β) {k : ℕ} (Y : Fin k → V) :
    PMF (∀ i : Fin k, α (Y i)) :=
  scm.entailedMapPMF (fun x i ↦ x (Y i))

lemma entailedTuplePMF_def (scm : DiscreteSCM V α β) {k : ℕ} (Y : Fin k → V) :
    scm.entailedTuplePMF Y = scm.entailedMapPMF (fun x i ↦ x (Y i)) :=
  rfl

end EvaluationAndEntailed

section Interventions

variable {V : Type u}

/-- Causal graph after replacing incoming edges of `v₀` with `newParents`. -/
def interveneGraph (D : Digraph V) (v₀ : V) (newParents : Set V) : Digraph V where
  Adj u v := (v = v₀ ∧ u ∈ newParents) ∨ (v ≠ v₀ ∧ D.Adj u v)

lemma interveneGraph_def (D : Digraph V) (v₀ : V) (newParents : Set V) :
    interveneGraph D v₀ newParents =
      ⟨fun u v ↦ (v = v₀ ∧ u ∈ newParents) ∨ (v ≠ v₀ ∧ D.Adj u v)⟩ :=
  rfl

@[simp, grind =]
theorem interveneGraph_adj (D : Digraph V) (v₀ : V) (newParents : Set V) (u v : V) :
    (interveneGraph D v₀ newParents).Adj u v ↔
      (v = v₀ ∧ u ∈ newParents) ∨ (v ≠ v₀ ∧ D.Adj u v) :=
  Iff.rfl

@[simp]
theorem interveneGraph_empty_eq_deleteInEdges (D : Digraph V) (v₀ : V) :
    interveneGraph D v₀ ∅ = D.deleteInEdges {v₀} := by
  ext u v
  simp [interveneGraph_adj, Digraph.deleteInEdges_adj]

/-- Exogenous noise type family after intervening on `v₀` with new noise type `β'`. -/
noncomputable def interveneNoiseType (β : V → Type v) (v₀ : V) (β' : Type v)
    (v : V) : Type v :=
  @ite (Type v) (v = v₀) (Classical.propDecidable (v = v₀)) β' (β v)

lemma interveneNoiseType_self (β : V → Type v) (v₀ : V) (β' : Type v) :
    interveneNoiseType β v₀ β' v₀ = β' := by
  dsimp only [interveneNoiseType]
  split_ifs with h
  · rfl
  · exact absurd rfl h

lemma interveneNoiseType_ne (β : V → Type v) {v₀ v : V} (β' : Type v) (hv : v ≠ v₀) :
    interveneNoiseType β v₀ β' v = β v := by
  dsimp only [interveneNoiseType]
  split_ifs with h
  · exact absurd h hv
  · rfl

@[instance_reducible] noncomputable instance instFintypeInterveneNoiseType
    (β : V → Type v) [∀ v, Fintype (β v)] (v₀ : V) (β' : Type v) [Fintype β'] (v : V) :
    Fintype (interveneNoiseType β v₀ β' v) :=
  @dite (Fintype (interveneNoiseType β v₀ β' v)) (v = v₀) (Classical.propDecidable _)
    (fun h ↦ Fintype.ofEquiv β'
      (Equiv.cast (h ▸ interveneNoiseType_self β v₀ β')).symm)
    (fun h ↦ Fintype.ofEquiv (β v)
      (Equiv.cast (interveneNoiseType_ne β β' h)).symm)

variable [Fintype V] {α : V → Type v} [∀ v, Fintype (α v)]
  {β : V → Type v} [∀ v, Fintype (β v)]

/-- General intervention `do(v₀ = f̃_{v₀}(newParents, Ñ))` on a finite discrete SCM (App. A). -/
noncomputable def intervene (scm : DiscreteSCM V α β) (v₀ : V)
    (newParents : Set V) {β' : Type v} [Fintype β']
    (f' : (∀ u : {u : V // u ∈ newParents}, α u.1) → β' → α v₀)
    (noise' : PMF β') (hacyc : (interveneGraph scm.graph v₀ newParents).IsAcyclic) :
    DiscreteSCM V α (interveneNoiseType β v₀ β') where
  graph := interveneGraph scm.graph v₀ newParents
  acyclic := hacyc
  structuralAssign v u b :=
    @dite (α v) (v = v₀) (Classical.propDecidable _)
      (fun hv ↦ hv.symm ▸ f'
        (fun w ↦ u ⟨w.1, (interveneGraph_adj _ _ _ _ _).mpr (.inl ⟨hv, w.2⟩)⟩)
        (cast (interveneNoiseType_self β v₀ β') (hv ▸ b)))
      (fun hv ↦ scm.structuralAssign v
        (fun w ↦ u ⟨w.1, (interveneGraph_adj _ _ _ _ _).mpr
          (.inr ⟨hv, Digraph.mem_inNeighborSet_iff.mp w.2⟩)⟩)
        (cast (interveneNoiseType_ne β β' hv) b))
  noise v :=
    @dite (PMF (interveneNoiseType β v₀ β' v)) (v = v₀) (Classical.propDecidable _)
      (fun hv ↦ hv.symm ▸ noise'.map (Equiv.cast (interveneNoiseType_self β v₀ β')).symm)
      (fun hv ↦ (scm.noise v).map (Equiv.cast (interveneNoiseType_ne β β' hv)).symm)

/-- Stochastic intervention `do(v₀ = X')` (App. A) setting `v₀` equal to a fresh exogenous
variable with distribution `q : PMF (α v₀)`. -/
noncomputable def stochasticIntervene (scm : DiscreteSCM V α β) (v₀ : V)
    (q : PMF (α v₀)) : DiscreteSCM V α (interveneNoiseType β v₀ (α v₀)) :=
  scm.intervene v₀ ∅ (fun _ x ↦ x) q
    (by rw [interveneGraph_empty_eq_deleteInEdges]; exact scm.acyclic.deleteInEdges {v₀})

lemma stochasticIntervene_def (scm : DiscreteSCM V α β) (v₀ : V) (q : PMF (α v₀)) :
    scm.stochasticIntervene v₀ q = scm.intervene v₀ ∅ (fun _ x ↦ x) q
      (by rw [interveneGraph_empty_eq_deleteInEdges]; exact scm.acyclic.deleteInEdges {v₀}) :=
  rfl

/-- Atomic intervention `do(v₀ = x₀)` (App. A) as the point-mass stochastic intervention
`PMF.pure x₀`. -/
noncomputable def atomicIntervene (scm : DiscreteSCM V α β) (v₀ : V)
    (x₀ : α v₀) : DiscreteSCM V α (interveneNoiseType β v₀ (α v₀)) :=
  scm.stochasticIntervene v₀ (PMF.pure x₀)

lemma atomicIntervene_def (scm : DiscreteSCM V α β) (v₀ : V) (x₀ : α v₀) :
    scm.atomicIntervene v₀ x₀ = scm.stochasticIntervene v₀ (PMF.pure x₀) :=
  rfl

private noncomputable def splitNoise (β : V → Type v) (v₀ : V) (β' : Type v) :
    (∀ v, interveneNoiseType β v₀ β' v) ≃ β' × (∀ u : {u : V // u ≠ v₀}, β u.1) :=
  let _ := Classical.decEq V
  (Equiv.piSplitAt v₀ (interveneNoiseType β v₀ β')).trans
    (Equiv.prodCongr (Equiv.cast (interveneNoiseType_self β v₀ β'))
      (Equiv.piCongrRight fun u ↦ Equiv.cast (interveneNoiseType_ne β β' u.2)))

omit [Fintype V] in
private lemma splitNoise_symm_self (β : V → Type v) (v₀ : V) (β' : Type v)
    (b' : β') (nRest : ∀ u : {u : V // u ≠ v₀}, β u.1) :
    (splitNoise β v₀ β').symm (b', nRest) v₀ =
      (Equiv.cast (interveneNoiseType_self β v₀ β')).symm b' := by
  let _ := Classical.decEq V
  simp [splitNoise, Equiv.piSplitAt]

omit [Fintype V] in
private lemma splitNoise_symm_ne (β : V → Type v) {v₀ w : V} (β' : Type v)
    (hw : w ≠ v₀) (b' : β') (nRest : ∀ u : {u : V // u ≠ v₀}, β u.1) :
    (splitNoise β v₀ β').symm (b', nRest) w =
      (Equiv.cast (interveneNoiseType_ne β β' hw)).symm (nRest ⟨w, hw⟩) := by
  let _ := Classical.decEq V
  simp [splitNoise, Equiv.piSplitAt, hw]

private lemma pi_intervene_noise [DecidableEq V] (scm : DiscreteSCM V α β)
    (v₀ : V) {β' : Type v} [Fintype β'] (newParents : Set V)
    (f' : (∀ u : {u : V // u ∈ newParents}, α u.1) → β' → α v₀)
    (noise' : PMF β') (hacyc : (interveneGraph scm.graph v₀ newParents).IsAcyclic)
    (b' : β') (nRest : ∀ u : {u : V // u ≠ v₀}, β u.1) :
    PMF.pi (scm.intervene v₀ newParents f' noise' hacyc).noise
      ((splitNoise β v₀ β').symm (b', nRest)) =
      noise' b' * ∏ u : {u : V // u ≠ v₀}, scm.noise u.1 (nRest u) := by
  rw [PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
  congr 1
  · rw [splitNoise_symm_self]
    dsimp only [intervene]
    rw [dite_eq_left rfl, PMF.map_apply, tsum_eq_single b']
    · simp
    · intro a ha
      have heq : (Equiv.cast (interveneNoiseType_self β v₀ β')).symm b' =
          (Equiv.cast (interveneNoiseType_self β v₀ β')).symm a → False :=
        fun h ↦ ha ((Equiv.cast (interveneNoiseType_self β v₀ β')).symm.injective h).symm
      exact ite_eq_right heq
  · rw [Finset.prod_subtype (Finset.univ.erase v₀) (p := fun w ↦ w ≠ v₀) (by simp)]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [splitNoise_symm_ne β β' w.2]
    dsimp only [intervene]
    rw [dite_eq_right w.2, PMF.map_apply, tsum_eq_single (nRest w)]
    · simp
    · intro a ha
      have heq : (Equiv.cast (interveneNoiseType_ne β β' w.2)).symm (nRest w) =
          (Equiv.cast (interveneNoiseType_ne β β' w.2)).symm a → False :=
        fun h ↦ ha ((Equiv.cast (interveneNoiseType_ne β β' w.2)).symm.injective h).symm
      exact ite_eq_right heq

private lemma stochasticIntervene_eval_eq_atomic (scm : DiscreteSCM V α β) (v₀ : V)
    (q : PMF (α v₀)) (x₀ : α v₀)
    (n : ∀ v, interveneNoiseType β v₀ (α v₀) v) :
    (scm.stochasticIntervene v₀ q).eval n = (scm.atomicIntervene v₀ x₀).eval n := by
  refine (scm.atomicIntervene v₀ x₀).eq_eval_of_forall_eq n _ fun v ↦ ?_
  rw [eval_eq, atomicIntervene_def, stochasticIntervene_def]
  rfl

private lemma atomicIntervene_eval_symm_self (scm : DiscreteSCM V α β) (v₀ : V)
    (x₀ x₀' : α v₀) (nRest : ∀ u : {u : V // u ≠ v₀}, β u.1) :
    (scm.atomicIntervene v₀ x₀).eval
      ((splitNoise β v₀ (α v₀)).symm (x₀', nRest)) v₀ = x₀' := by
  rw [eval_eq, atomicIntervene_def, stochasticIntervene_def]
  dsimp only [intervene]
  rw [dite_eq_left rfl, splitNoise_symm_self]
  exact (Equiv.cast (interveneNoiseType_self β v₀ (α v₀))).apply_symm_apply x₀'

/-- Mixture formula for `do(v₀ = q)` applied to any observable `g : (∀ v, α v) → γ`. -/
theorem stochasticIntervene_map_eq_sum (scm : DiscreteSCM V α β) (v₀ : V)
    (q : PMF (α v₀)) {γ : Type*} (g : (∀ v, α v) → γ) (y : γ) :
    ((scm.stochasticIntervene v₀ q).entailedMapPMF g) y =
      ∑ x₀ : α v₀, q x₀ * ((scm.atomicIntervene v₀ x₀).entailedMapPMF g) y := by
  classical
  let Φ := splitNoise β v₀ (α v₀)
  let ev (x₀ : α v₀) (nRest : ∀ u : {u : V // u ≠ v₀}, β u.1) : ∀ v, α v :=
    (scm.atomicIntervene v₀ x₀).eval (Φ.symm (x₀, nRest))
  have hstoch_eval : ∀ x₀ nRest,
      (scm.stochasticIntervene v₀ q).eval (Φ.symm (x₀, nRest)) = ev x₀ nRest := fun x₀ nRest ↦
    stochasticIntervene_eval_eq_atomic scm v₀ q x₀ (Φ.symm (x₀, nRest))
  have hatom_eval : ∀ x₀ x₀' nRest,
      (scm.atomicIntervene v₀ x₀).eval (Φ.symm (x₀', nRest)) = ev x₀' nRest :=
    fun x₀ x₀' nRest ↦ by
      rw [atomicIntervene_def, stochasticIntervene_eval_eq_atomic scm v₀ (PMF.pure x₀) x₀']
  rw [entailedMapPMF_def, entailedJointPMF_def, PMF.map_comp, PMF.map_apply,
    tsum_fintype, ← Φ.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x₀ _ ↦ ?_
  rw [entailedMapPMF_def, entailedJointPMF_def, PMF.map_comp, PMF.map_apply, tsum_fintype,
    ← Φ.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single x₀]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun nRest _ ↦ ?_
    simp only [Function.comp_apply, hstoch_eval, hatom_eval]
    split_ifs with hy
    · rw [stochasticIntervene_def, pi_intervene_noise, atomicIntervene_def,
        stochasticIntervene_def, pi_intervene_noise, PMF.pure_apply, ite_eq_left rfl, one_mul]
    · rw [mul_zero]
  · intro x₀' _ hxne
    refine Finset.sum_eq_zero fun nRest _ ↦ ?_
    split_ifs with hy
    · rw [atomicIntervene_def, stochasticIntervene_def, pi_intervene_noise, PMF.pure_apply,
        ite_eq_right hxne, zero_mul]
    · rfl
  · simp

/-- Joint probability factorization
`P^{do(X = X')}(X = x, g(·) = y) = p_{X'}(x) P^{do(X = x)}(g = y)`. -/
theorem stochasticIntervene_joint_decomp (scm : DiscreteSCM V α β) (v₀ : V)
    (q : PMF (α v₀)) {γ : Type*} (g : (∀ v, α v) → γ) (x₀ : α v₀) (y : γ) :
    ((scm.stochasticIntervene v₀ q).entailedMapPMF (fun ω ↦ (ω v₀, g ω))) (x₀, y) =
      q x₀ * ((scm.atomicIntervene v₀ x₀).entailedMapPMF g) y := by
  classical
  let Φ := splitNoise β v₀ (α v₀)
  rw [stochasticIntervene_map_eq_sum scm v₀ q (fun ω ↦ (ω v₀, g ω)) (x₀, y),
    Finset.sum_eq_single x₀]
  · congr 1
    simp only [entailedMapPMF_def, entailedJointPMF_def]
    rw [PMF.map_comp, PMF.map_comp, PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype,
      ← Φ.symm.sum_comp, ← Φ.symm.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x₀' _ ↦ Finset.sum_congr rfl fun nRest _ ↦ ?_
    simp only [Function.comp_apply]
    by_cases hx : x₀' = x₀
    · subst hx
      have hself : (scm.atomicIntervene v₀ x₀').eval (Φ.symm (x₀', nRest)) v₀ = x₀' :=
        atomicIntervene_eval_symm_self scm v₀ x₀' x₀' nRest
      by_cases hg : y = g ((scm.atomicIntervene v₀ x₀').eval (Φ.symm (x₀', nRest)))
      · simp [hself, hg]
      · simp [Prod.ext_iff, hself, hg]
    · have hp0 : PMF.pi (scm.atomicIntervene v₀ x₀).noise (Φ.symm (x₀', nRest)) = 0 := by
        rw [atomicIntervene_def, stochasticIntervene_def, pi_intervene_noise, PMF.pure_apply,
          ite_eq_right hx, zero_mul]
      simp [hp0]
  · intro x₀' _ hxne
    have hzero : ((scm.atomicIntervene v₀ x₀').entailedMapPMF (fun ω ↦ (ω v₀, g ω))) (x₀, y) =
        0 := by
      rw [entailedMapPMF_def, entailedJointPMF_def, PMF.map_comp, PMF.map_apply, tsum_fintype,
        ← Φ.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun x₀'' _ ↦ Finset.sum_eq_zero fun nRest _ ↦ ?_
      simp only [Function.comp_apply]
      by_cases hx : x₀'' = x₀'
      · subst hx
        have hself : (scm.atomicIntervene v₀ x₀'').eval (Φ.symm (x₀'', nRest)) v₀ = x₀'' :=
          atomicIntervene_eval_symm_self scm v₀ x₀'' x₀'' nRest
        simp [hself, hxne.symm]
      · have hp0 : PMF.pi (scm.atomicIntervene v₀ x₀').noise (Φ.symm (x₀'', nRest)) = 0 := by
          rw [atomicIntervene_def, stochasticIntervene_def, pi_intervene_noise, PMF.pure_apply,
            ite_eq_right hx, zero_mul]
        simp [hp0]
    rw [hzero, mul_zero]
  · simp

/-- Under a stochastic intervention `do(X = X')`, the marginal distribution of `X` equals `p_{X'}`.
-/
@[simp]
theorem stochasticIntervene_var_self (scm : DiscreteSCM V α β) (X : V) (q : PMF (α X)) :
    (scm.stochasticIntervene X q).entailedVarPMF X = q := by
  ext x₀
  rw [entailedVarPMF_def]
  have h := scm.stochasticIntervene_joint_decomp X q (fun _ ↦ Unit.unit) x₀ Unit.unit
  have h1 : ((scm.stochasticIntervene X q).entailedMapPMF
      (fun ω ↦ (ω X, Unit.unit))) (x₀, Unit.unit) =
      ((scm.stochasticIntervene X q).entailedMapPMF (fun ω ↦ ω X)) x₀ := by
    rw [entailedMapPMF_def, entailedMapPMF_def, PMF.map_apply, PMF.map_apply]
    refine tsum_congr fun ω ↦ ?_
    by_cases hω : x₀ = ω X <;> simp [hω]
  have h2 : ((scm.atomicIntervene X x₀).entailedMapPMF
      (fun _ : ∀ v, α v ↦ Unit.unit)) Unit.unit = 1 := by
    rw [entailedMapPMF_def, PMF.map_const, PMF.pure_apply, ite_eq_left rfl]
  rw [h1, h2, mul_one] at h
  exact h

/-- Under an atomic intervention `do(X = x)`, the marginal distribution of `X` is `PMF.pure x`. -/
@[simp]
theorem atomicIntervene_var_self (scm : DiscreteSCM V α β) (X : V) (x : α X) :
    (scm.atomicIntervene X x).entailedVarPMF X = PMF.pure x :=
  scm.stochasticIntervene_var_self X (PMF.pure x)

/-- Under an atomic intervention `do(v₀ = x₀)`, any trajectory `ω : ∀ v, α v` compatible with
`ω v₀ = x₀` and downstream structural assignments for a noise vector `n : ∀ v, β v` equals
`(scm.atomicIntervene v₀ x₀).eval` on the lifted noise vector; in particular, `entailedMapPMF g`
is the pushforward of `PMF.pi (fun u ↦ scm.noise u)` on the remaining coordinates `u ≠ v₀`. -/
theorem atomicIntervene_entailedMapPMF_eq (scm : DiscreteSCM V α β) (v₀ : V) (x₀ : α v₀)
    {γ : Type*} (g : (∀ v, α v) → γ) (ev : (∀ v, β v) → ∀ v, α v)
    (hself : ∀ n, ev n v₀ = x₀)
    (hother : ∀ n (v : V), v ≠ v₀ →
      ev n v = scm.structuralAssign v (fun u ↦ ev n u.1) (n v)) :
    (scm.atomicIntervene v₀ x₀).entailedMapPMF g = (PMF.pi scm.noise).map (g ∘ ev) := by
  classical
  let Φ := splitNoise β v₀ (α v₀)
  let Ψ := (Equiv.piSplitAt v₀ β)
  have hev_eq : ∀ (b0 : β v₀) (nRest : ∀ u : {u : V // u ≠ v₀}, β u.1),
      (scm.atomicIntervene v₀ x₀).eval (Φ.symm (x₀, nRest)) = ev (Ψ.symm (b0, nRest)) := by
    intro b0 nRest
    refine ((scm.atomicIntervene v₀ x₀).eq_eval_of_forall_eq _ _ fun v ↦ ?_).symm
    rw [atomicIntervene_def, stochasticIntervene_def]
    dsimp only [intervene]
    by_cases hv : v = v₀
    · rw [dite_eq_left hv]
      subst hv
      rw [hself, splitNoise_symm_self]
      have hcast := (Equiv.cast (interveneNoiseType_self β v (α v))).apply_symm_apply x₀
      exact hcast.symm
    · rw [dite_eq_right hv, hother _ v hv]
      have hne : Ψ.symm (b0, nRest) v = nRest ⟨v, hv⟩ := by simp [Ψ, Equiv.piSplitAt, hv]
      rw [hne, splitNoise_symm_ne β (α v₀) hv]
      congr 1
      exact ((Equiv.cast (interveneNoiseType_ne β (α v₀) hv)).apply_symm_apply _).symm
  ext y
  rw [entailedMapPMF_def, entailedJointPMF_def, PMF.map_comp, PMF.map_apply, tsum_fintype,
    ← Φ.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single x₀]
  · rw [PMF.map_apply, tsum_fintype, ← Ψ.symm.sum_comp, Fintype.sum_prod_type]
    have hsum_b : (∑ b0 : β v₀, ∑ nRest : ∀ u : {u : V // u ≠ v₀}, β u.1,
        if y = (g ∘ ev) (Ψ.symm (b0, nRest)) then PMF.pi scm.noise (Ψ.symm (b0, nRest)) else 0) =
        (∑ b0 : β v₀, scm.noise v₀ b0) *
          ∑ nRest : ∀ u : {u : V // u ≠ v₀}, β u.1,
            if y = g ((scm.atomicIntervene v₀ x₀).eval (Φ.symm (x₀, nRest))) then
              ∏ u : {u : V // u ≠ v₀}, scm.noise u.1 (nRest u)
            else 0 := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun b0 _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun nRest _ ↦ ?_
      simp only [Function.comp_apply, hev_eq b0 nRest]
      split_ifs with hy
      · rw [PMF.pi_apply, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀)]
        congr 1
        · have h0 : Ψ.symm (b0, nRest) v₀ = b0 := by simp [Ψ, Equiv.piSplitAt]
          rw [h0]
        · rw [Finset.prod_subtype (Finset.univ.erase v₀) (p := fun w ↦ w ≠ v₀) (by simp)]
          refine Finset.prod_congr rfl fun w _ ↦ ?_
          have hw : Ψ.symm (b0, nRest) w.1 = nRest w := by simp [Ψ, Equiv.piSplitAt, w.2]
          rw [hw]
      · simp
    have hsum1 : (∑ b0 : β v₀, scm.noise v₀ b0) = 1 := by
      simpa [tsum_fintype] using (scm.noise v₀).tsum_coe
    rw [hsum_b, hsum1, one_mul]
    refine Finset.sum_congr rfl fun nRest _ ↦ ?_
    simp only [Function.comp_apply]
    split_ifs with hy
    · rw [atomicIntervene_def, stochasticIntervene_def, pi_intervene_noise, PMF.pure_apply,
        ite_eq_left rfl, one_mul]
    · rfl
  · intro x₀' _ hxne
    refine Finset.sum_eq_zero fun nRest _ ↦ ?_
    split_ifs with hy
    · rw [atomicIntervene_def, stochasticIntervene_def, pi_intervene_noise, PMF.pure_apply,
        ite_eq_right hxne, zero_mul]
    · rfl
  · simp

/-- Total causal effect `X →_tot Y`: there exists `x : α X` with `p_Y^{do(X = x)} ≠ p_Y`. -/
def HasTotalCausalEffect (scm : DiscreteSCM V α β) (X Y : V) : Prop :=
  ∃ x : α X, (scm.atomicIntervene X x).entailedVarPMF Y ≠ scm.entailedVarPMF Y

lemma hasTotalCausalEffect_def (scm : DiscreteSCM V α β) (X Y : V) :
    scm.HasTotalCausalEffect X Y =
      ∃ x : α X, (scm.atomicIntervene X x).entailedVarPMF Y ≠ scm.entailedVarPMF Y :=
  rfl

@[simp, grind =]
theorem hasTotalCausalEffect_iff {scm : DiscreteSCM V α β} {X Y : V} :
    scm.HasTotalCausalEffect X Y ↔
      ∃ x : α X, (scm.atomicIntervene X x).entailedVarPMF Y ≠ scm.entailedVarPMF Y :=
  Iff.rfl

private lemma atomicIntervene_eval_of_not_reachable (scm : DiscreteSCM V α β)
    (X : V) (x₀ : α X) (n : ∀ v, β v)
    (n' : ∀ v, interveneNoiseType β X (α X) v)
    (hn : ∀ (v : V) (hv : v ≠ X), cast (interveneNoiseType_ne β (α X) hv) (n' v) = n v)
    (w : V) (hw : ¬ ReflTransGen scm.graph.Adj X w) :
    (scm.atomicIntervene X x₀).eval n' w = scm.eval n w := by
  induction w using scm.wellFounded_adj.induction with
  | h w ih =>
    have hwX : w ≠ X := fun hweq ↦ hw (hweq ▸ .refl)
    rw [eval_eq, eval_eq, atomicIntervene_def, stochasticIntervene_def]
    dsimp only [intervene]
    rw [dite_eq_right hwX, hn w hwX]
    congr 1
    funext u
    have hu_reach : ¬ ReflTransGen scm.graph.Adj X u.1 := fun hXu ↦
      hw (hXu.tail (Digraph.mem_inNeighborSet_iff.mp u.2))
    exact ih u.1 (Digraph.mem_inNeighborSet_iff.mp u.2) hu_reach

/-- If `Y` is not reachable from `X` in `scm.graph`, then `X` has no total causal effect on `Y`.
-/
theorem not_hasTotalCausalEffect_of_not_reachable (scm : DiscreteSCM V α β)
    {X Y : V} (hreach : ¬ ReflTransGen scm.graph.Adj X Y) :
    ¬ scm.HasTotalCausalEffect X Y := by
  classical
  rintro ⟨x₀, hne⟩
  apply hne
  ext y
  let Φ := splitNoise β X (α X)
  let Ψ : (∀ v, β v) ≃ β X × (∀ u : {u : V // u ≠ X}, β u.1) :=
    (Equiv.piSplitAt X β).trans (Equiv.prodCongr (Equiv.refl _) (Equiv.refl _))
  have hev_eq : ∀ (bX : β X) (nRest : ∀ u : {u : V // u ≠ X}, β u.1),
      (scm.atomicIntervene X x₀).eval (Φ.symm (x₀, nRest)) Y =
        scm.eval (Ψ.symm (bX, nRest)) Y := fun bX nRest ↦ by
    refine atomicIntervene_eval_of_not_reachable scm X x₀
      (Ψ.symm (bX, nRest)) (Φ.symm (x₀, nRest)) (fun v hv ↦ ?_) Y hreach
    rw [splitNoise_symm_ne β (α X) hv]
    have hcast : cast (interveneNoiseType_ne β (α X) hv)
        ((Equiv.cast (interveneNoiseType_ne β (α X) hv)).symm (nRest ⟨v, hv⟩)) =
        nRest ⟨v, hv⟩ :=
      (Equiv.cast (interveneNoiseType_ne β (α X) hv)).apply_symm_apply _
    rw [hcast]
    simp [Ψ, Equiv.piSplitAt, hv]
  rw [entailedVarPMF_def, entailedMapPMF_def, entailedJointPMF_def, PMF.map_comp, PMF.map_apply,
    tsum_fintype, ← Φ.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_eq_single x₀]
  · rw [entailedVarPMF_def, entailedMapPMF_def, entailedJointPMF_def, PMF.map_comp, PMF.map_apply,
      tsum_fintype, ← Ψ.symm.sum_comp, Fintype.sum_prod_type]
    have hsum_bX : (∑ bX : β X, ∑ nRest : ∀ u : {u : V // u ≠ X}, β u.1,
        if y = ((fun x ↦ x Y) ∘ scm.eval) (Ψ.symm (bX, nRest)) then
          PMF.pi scm.noise (Ψ.symm (bX, nRest)) else 0) =
        ∑ bX : β X, (scm.noise X bX) * ∑ nRest : ∀ u : {u : V // u ≠ X}, β u.1,
          if y = ((fun x ↦ x Y) ∘ (scm.atomicIntervene X x₀).eval) (Φ.symm (x₀, nRest)) then
            ∏ u : {u : V // u ≠ X}, scm.noise u.1 (nRest u) else 0 := by
      refine Finset.sum_congr rfl fun bX _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun nRest _ ↦ ?_
      simp only [Function.comp_apply]
      by_cases hy : y = (scm.atomicIntervene X x₀).eval (Φ.symm (x₀, nRest)) Y
      · have hy' : y = scm.eval (Ψ.symm (bX, nRest)) Y := hy.trans (hev_eq bX nRest)
        rw [ite_eq_left hy, ite_eq_left hy', PMF.pi_apply,
          ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ X)]
        have hself : Ψ.symm (bX, nRest) X = bX := by simp [Ψ, Equiv.piSplitAt]
        rw [hself]
        congr 1
        rw [Finset.prod_subtype (Finset.univ.erase X) (p := fun w ↦ w ≠ X) (by simp)]
        refine Finset.prod_congr rfl fun w _ ↦ ?_
        have hne' : Ψ.symm (bX, nRest) w.1 = nRest w := by simp [Ψ, Equiv.piSplitAt, w.2]
        rw [hne']
      · have hy' : y ≠ scm.eval (Ψ.symm (bX, nRest)) Y :=
          fun h ↦ hy (h.trans (hev_eq bX nRest).symm)
        rw [ite_eq_right hy, ite_eq_right hy', mul_zero]
    rw [hsum_bX, ← Finset.sum_mul]
    have hpiX : (∑ bX : β X, scm.noise X bX) = 1 := by
      simpa [tsum_fintype] using (scm.noise X).tsum_coe
    rw [hpiX, one_mul]
    refine Finset.sum_congr rfl fun nRest _ ↦ ?_
    simp only [Function.comp_apply]
    split_ifs with hy
    · rw [atomicIntervene_def, stochasticIntervene_def, pi_intervene_noise, PMF.pure_apply,
        ite_eq_left rfl, one_mul]
    · rfl
  · intro x₀' _ hxne
    refine Finset.sum_eq_zero fun nRest _ ↦ ?_
    split_ifs with hy
    · rw [atomicIntervene_def, stochasticIntervene_def, pi_intervene_noise, PMF.pure_apply,
        ite_eq_right hxne, zero_mul]
    · rfl
  · simp

end Interventions

end

end DiscreteSCM

end DiscreteSCM

end Papers.arxiv_2402_01341
