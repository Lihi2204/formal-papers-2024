module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blake Bates, Zhanar Berikkyzy, Nick Chiem,
   Gabriel Elvin, Risa Fines, Maja Lie, Hanna Mikulás, Isaac Reiter, Kevin Zhou, "Bounds for
   Rainbow-uncommon Graphs", arXiv:2403.04055v1, https://arxiv.org/abs/2403.04055v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04055.Defs
public import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Iterated Blow-up Method and Rainbow-uncommonness Criterion (arXiv:2403.04055)

This file formalizes the iterated blow-up construction, the recurrence and asymptotic lower bound
of Lemma 1 (`lem-main`), the random-coloring expectation asymptotic (`eq-random`), the blow-up
criterion (`eq-y-criterion`), and Theorem 1 (`thm-old`) of Bates et al., *Bounds for
Rainbow-uncommon Graphs* (`arXiv:2403.04055`):

* `iteratedBlowup` and `iteratedBlowup_surjective`: recursive iterated blow-up edge-coloring of
  $E(K_{b^k})$ from a base $r$-coloring of $E(K_b)$.
* `blowup_rainbowCopyCount_recurrence`, `blowup_rainbowCopyCount_closed_form`, and
  `blowup_rainbowCopyCount_asymptotic`: Lemma 1 (`lem-main`), giving the recurrence
  $F(b^{k+1}) \ge b F(b^k) + a (b^k)^t$, its closed-form lower bound
  $a ((b^k)^t - b^k) / (b^t - b)$, and the asymptotic form $a (b^k)^t / (b^t - b) + O((b^k)^{t-1})$.
* `expected_rainbow_copies_asymptotic`: Equation (`eq-random`), comparing the expected number of
  rainbow copies of $H$ in a uniformly random $r$-coloring of $E(K_n)$ with its leading term.
* `isRainbowUncommon_of_blowup_criterion`: Equation (`eq-y-criterion`), showing that a base
  coloring of $K_b$ exceeding the threshold forces $H$ to be $r$-rainbow-uncommon.
* `isRainbowUncommon_completeGraph_of_injective_bound` and `theorem_erdosHajnal_deSilva`:
  Theorem 1 (`thm-old`), proving that $K_t$ is $\binom{t}{2}$-rainbow-uncommon for all $t \ge 3$.
-/

namespace Papers.arxiv_2403_04055

open SimpleGraph Finset Filter Topology Asymptotics

public section

/-! ### Iterated Blow-up Edge-Coloring -/

/-- Canonical equivalence identifying `Fin b × Fin (b ^ k)` with `Fin (b ^ (k + 1))`. -/
private def blowupEquiv (b k : ℕ) : Fin b × Fin (b ^ k) ≃ Fin (b ^ (k + 1)) :=
  finProdFinEquiv.trans (finCongr (pow_succ' b k).symm)

/-- Graph isomorphism between the complete graphs on `Fin b × Fin (b ^ k)` and
`Fin (b ^ (k + 1))`. -/
private def blowupIso (b k : ℕ) :
    (⊤ : SimpleGraph (Fin b × Fin (b ^ k))) ≃g (⊤ : SimpleGraph (Fin (b ^ (k + 1)))) where
  toEquiv := blowupEquiv b k
  map_rel_iff' := by intro x y; simp

/-- One-step blow-up coloring on `Fin b × Fin m`: edges within the same part inherit `d`, while
edges between distinct parts inherit `c`. -/
private def blowupProd {b m r : ℕ} (c : SimpleGraph.TopEdgeLabeling (Fin b) (Fin r))
    (d : SimpleGraph.TopEdgeLabeling (Fin m) (Fin r)) :
    SimpleGraph.TopEdgeLabeling (Fin b × Fin m) (Fin r) :=
  SimpleGraph.EdgeLabeling.mk
    (fun u v (h : u ≠ v) =>
      if hi : u.1 = v.1 then
        d.get u.2 v.2 (fun hx => h (Prod.ext hi hx))
      else
        c.get u.1 v.1 hi)
    (fun u v h => by
      split_ifs with h1 h2 h3
      · exact d.get_comm _ _ _
      · exact absurd h1.symm h2
      · exact absurd h3.symm h1
      · exact c.get_comm _ _ _)

private lemma blowupProd_get_eq {b m r : ℕ} (c : SimpleGraph.TopEdgeLabeling (Fin b) (Fin r))
    (d : SimpleGraph.TopEdgeLabeling (Fin m) (Fin r))
    {u v : Fin b × Fin m} (h : u ≠ v) (hi : u.1 = v.1) :
    (blowupProd c d).get u v h = d.get u.2 v.2 (fun hx => h (Prod.ext hi hx)) := by
  change (if h' : u.1 = v.1 then _ else _) = _
  simp [hi]

private lemma blowupProd_get_ne {b m r : ℕ} (c : SimpleGraph.TopEdgeLabeling (Fin b) (Fin r))
    (d : SimpleGraph.TopEdgeLabeling (Fin m) (Fin r))
    {u v : Fin b × Fin m} (h : u ≠ v) (hi : u.1 ≠ v.1) :
    (blowupProd c d).get u v h = c.get u.1 v.1 hi := by
  change (if h' : u.1 = v.1 then _ else _) = _
  simp [hi]

/-- The `k`-fold iterated blow-up of an `r`-coloring `c` of the complete graph on `Fin b`,
producing an `r`-coloring of the complete graph on `Fin (b ^ k)`. -/
def iteratedBlowup {b r : ℕ} (c : SimpleGraph.TopEdgeLabeling (Fin b) (Fin r)) :
    (k : ℕ) → SimpleGraph.TopEdgeLabeling (Fin (b ^ k)) (Fin r)
  | 0 => fun e =>
      False.elim (by
        rcases e with ⟨s, hs⟩
        induction s using Sym2.inductionOn with
        | _ x y =>
          have hxy : x ≠ y := hs
          have hx := x.isLt
          have hy := y.isLt
          simp only [pow_zero] at hx hy
          exact hxy (Fin.ext (by omega)))
  | k + 1 =>
      EdgeLabeling.pullback (blowupProd c (iteratedBlowup c k)) (blowupIso b k).symm.toHom

/-- If the base coloring `c` is surjective on colors, then every iterated blow-up
`iteratedBlowup c k` with `k ≥ 1` is also surjective on colors. -/
lemma iteratedBlowup_surjective {b r k : ℕ} (c : SimpleGraph.TopEdgeLabeling (Fin b) (Fin r))
    (hc : Function.Surjective (fun e => c e)) (hk : 1 ≤ k) :
    Function.Surjective (fun e => iteratedBlowup c k e) := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  intro j
  obtain ⟨⟨s, hs⟩, hcs⟩ := hc j
  induction s using Sym2.inductionOn with
  | _ i₁ i₂ =>
    have hi : i₁ ≠ i₂ := hs
    have hb : 0 < b := Fin.pos i₁
    let x₀ : Fin (b ^ k') := ⟨0, Nat.pow_pos hb⟩
    let u : Fin (b ^ (k' + 1)) := blowupEquiv b k' (i₁, x₀)
    let v : Fin (b ^ (k' + 1)) := blowupEquiv b k' (i₂, x₀)
    have huv_prod : (i₁, x₀) ≠ (i₂, x₀) := fun h => hi (congrArg Prod.fst h)
    have huv : u ≠ v := fun h => huv_prod ((blowupEquiv b k').injective h)
    refine ⟨⟨s(u, v), huv⟩, ?_⟩
    have hu : (blowupIso b k').symm u = (i₁, x₀) := (blowupEquiv b k').symm_apply_apply _
    have hv : (blowupIso b k').symm v = (i₂, x₀) := (blowupEquiv b k').symm_apply_apply _
    have hstep : iteratedBlowup c (k' + 1) ⟨s(u, v), huv⟩ =
        (blowupProd c (iteratedBlowup c k')).get (i₁, x₀) (i₂, x₀) huv_prod := by
      change (blowupProd c (iteratedBlowup c k'))
        ((blowupIso b k').symm.toHom.mapEdgeSet ⟨s(u, v), huv⟩) = _
      change (blowupProd c (iteratedBlowup c k'))
        ⟨s((blowupIso b k').symm u, (blowupIso b k').symm v), _⟩ = _
      simp only [EdgeLabeling.get, hu, hv]
    change iteratedBlowup c (k' + 1) ⟨s(u, v), huv⟩ = j
    rw [hstep, blowupProd_get_ne c (iteratedBlowup c k') huv_prod hi]
    exact hcs

/-! ### Blow-up Recurrence and Closed-Form Lower Bound -/

/-- Embedding of `K_m` into the `i`-th part `{i} × Fin m` of `K_{b × m}`. -/
private def partEmb {b m : ℕ} (i : Fin b) :
    (⊤ : SimpleGraph (Fin m)) ↪g (⊤ : SimpleGraph (Fin b × Fin m)) where
  toFun x := (i, x)
  inj' _ _ h := congrArg Prod.snd h
  map_rel_iff' := by intro x y; simp

private lemma pullback_blowupProd_partEmb {b m r : ℕ}
    (c : SimpleGraph.TopEdgeLabeling (Fin b) (Fin r))
    (d : SimpleGraph.TopEdgeLabeling (Fin m) (Fin r)) (i : Fin b) :
    EdgeLabeling.pullback (blowupProd c d) (partEmb i).toHom = d := by
  refine EdgeLabeling.ext_get ?_
  intro x y hxy
  change (blowupProd c d).get (i, x) (i, y) _ = d.get x y hxy
  exact blowupProd_get_eq c d (u := (i, x)) (v := (i, y)) _ rfl

/-- Graph isomorphism between a subgraph `G'` and its image under a graph embedding. -/
private noncomputable def subgraphMapEmbIso {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (f : G₁ ↪g G₂) (G' : G₁.Subgraph) :
    G'.coe ≃g (G'.map f.toHom).coe where
  toEquiv :=
    { toFun := fun x => ⟨f x.1, ⟨x.1, x.2, rfl⟩⟩
      invFun := fun y => ⟨Classical.choose y.2, (Classical.choose_spec y.2).1⟩
      left_inv := fun x => Subtype.ext (f.injective
        (Classical.choose_spec (⟨x.1, x.2, rfl⟩ : ∃ a ∈ G'.verts, f a = f x.1)).2)
      right_inv := fun y => Subtype.ext (Classical.choose_spec y.2).2 }
  map_rel_iff' := by
    intro a b
    constructor
    · rintro ⟨x, y, hxy, hx, hy⟩
      rwa [f.injective hx, f.injective hy] at hxy
    · intro hab
      exact ⟨a.1, b.1, hab, rfl, rfl⟩

private lemma subgraph_map_injective_of_emb {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (f : G₁ ↪g G₂) {G₁' G₂' : G₁.Subgraph}
    (hmap : G₁'.map f.toHom = G₂'.map f.toHom) : G₁' = G₂' := by
  ext x y
  · constructor
    · intro hx
      have : f x ∈ (G₂'.map f.toHom).verts := hmap ▸ ⟨x, hx, rfl⟩
      rcases this with ⟨z, hz, hzx⟩
      rwa [f.injective hzx] at hz
    · intro hx
      have : f x ∈ (G₁'.map f.toHom).verts := hmap.symm ▸ ⟨x, hx, rfl⟩
      rcases this with ⟨z, hz, hzx⟩
      rwa [f.injective hzx] at hz
  · constructor
    · intro hxy
      have : (G₂'.map f.toHom).Adj (f x) (f y) := hmap ▸ ⟨x, y, hxy, rfl, rfl⟩
      rcases this with ⟨a, b, hab, hax, hby⟩
      rwa [f.injective hax, f.injective hby] at hab
    · intro hxy
      have : (G₁'.map f.toHom).Adj (f x) (f y) := hmap.symm ▸ ⟨x, y, hxy, rfl, rfl⟩
      rcases this with ⟨a, b, hab, hax, hby⟩
      rwa [f.injective hax, f.injective hby] at hab

/-- Lift a subgraph `G₀` of `K_b` along a choice function `φ : G₀.verts → Fin m` to a transversal
subgraph of `K_{b × m}`. -/
private def liftTransversal {b m : ℕ}
    (p : Σ G₀ : (⊤ : SimpleGraph (Fin b)).Subgraph, G₀.verts → Fin m) :
    (⊤ : SimpleGraph (Fin b × Fin m)).Subgraph where
  verts := {u : Fin b × Fin m | ∃ h : u.1 ∈ p.1.verts, u.2 = p.2 ⟨u.1, h⟩}
  Adj u v :=
    ∃ (hu : u.1 ∈ p.1.verts) (hv : v.1 ∈ p.1.verts),
      u.2 = p.2 ⟨u.1, hu⟩ ∧ v.2 = p.2 ⟨v.1, hv⟩ ∧ p.1.Adj u.1 v.1
  adj_sub := by
    rintro u v ⟨_, _, _, _, huv⟩ heq
    exact p.1.adj_sub huv (congrArg Prod.fst heq)
  edge_vert := by
    rintro u v ⟨hu, _, hu2, _, _⟩
    exact ⟨hu, hu2⟩
  symm := ⟨by
    rintro u v ⟨hu, hv, hu2, hv2, huv⟩
    exact ⟨hv, hu, hv2, hu2, p.1.symm.symm _ _ huv⟩⟩

private def liftTransversalIso {b m : ℕ}
    (G₀ : (⊤ : SimpleGraph (Fin b)).Subgraph) (φ : G₀.verts → Fin m) :
    G₀.coe ≃g (liftTransversal ⟨G₀, φ⟩).coe where
  toEquiv :=
    { toFun := fun x => ⟨(x.1, φ x), ⟨x.2, rfl⟩⟩
      invFun := fun u => ⟨u.1.1, u.2.1⟩
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun u => Subtype.ext (Prod.ext rfl u.2.2.symm) }
  map_rel_iff' := by
    intro x y
    constructor
    · rintro ⟨_, _, _, _, h⟩; exact h
    · intro h; exact ⟨x.2, y.2, rfl, rfl, h⟩

private lemma isRainbow_liftTransversal {b m r : ℕ}
    (c : SimpleGraph.TopEdgeLabeling (Fin b) (Fin r))
    (d : SimpleGraph.TopEdgeLabeling (Fin m) (Fin r))
    (G₀ : (⊤ : SimpleGraph (Fin b)).Subgraph) (φ : G₀.verts → Fin m)
    (hG₀ : IsRainbow c G₀) :
    IsRainbow (blowupProd c d) (liftTransversal ⟨G₀, φ⟩) := by
  rw [isRainbow_iff] at hG₀ ⊢
  intro e₁ e₂ h₁ h₂ heq
  rcases e₁ with ⟨s₁, hs₁⟩
  rcases e₂ with ⟨s₂, hs₂⟩
  induction s₁ using Sym2.inductionOn with
  | _ u₁ v₁ =>
    induction s₂ using Sym2.inductionOn with
    | _ u₂ v₂ =>
      dsimp only [liftTransversal, Subgraph.mem_edgeSet] at h₁ h₂
      rcases h₁ with ⟨hu₁, hv₁, hu₁2, hv₁2, hadj₁⟩
      rcases h₂ with ⟨hu₂, hv₂, hu₂2, hv₂2, hadj₂⟩
      have hne₁ : u₁.1 ≠ v₁.1 := G₀.adj_sub hadj₁
      have hne₂ : u₂.1 ≠ v₂.1 := G₀.adj_sub hadj₂
      have hc₁ : blowupProd c d ⟨s(u₁, v₁), hs₁⟩ = c ⟨s(u₁.1, v₁.1), hne₁⟩ :=
        blowupProd_get_ne c d hs₁ hne₁
      have hc₂ : blowupProd c d ⟨s(u₂, v₂), hs₂⟩ = c ⟨s(u₂.1, v₂.1), hne₂⟩ :=
        blowupProd_get_ne c d hs₂ hne₂
      have heq' : c ⟨s(u₁.1, v₁.1), hne₁⟩ = c ⟨s(u₂.1, v₂.1), hne₂⟩ := by
        rw [← hc₁, ← hc₂]; exact heq
      have h1mem : (⟨s(u₁.1, v₁.1), hne₁⟩ : (⊤ : SimpleGraph (Fin b)).edgeSet).1 ∈ G₀.edgeSet :=
        hadj₁
      have h2mem : (⟨s(u₂.1, v₂.1), hne₂⟩ : (⊤ : SimpleGraph (Fin b)).edgeSet).1 ∈ G₀.edgeSet :=
        hadj₂
      have hsym : s(u₁.1, v₁.1) = s(u₂.1, v₂.1) :=
        congrArg Subtype.val (hG₀ h1mem h2mem heq')
      apply Subtype.ext
      change s(u₁, v₁) = s(u₂, v₂)
      rcases Sym2.eq_iff.1 hsym with ⟨h11, h22⟩ | ⟨h12, h21⟩
      · have huEq : u₁ = u₂ := Prod.ext h11 (by
          rw [hu₁2, hu₂2]; exact congrArg φ (Subtype.ext h11))
        have hvEq : v₁ = v₂ := Prod.ext h22 (by
          rw [hv₁2, hv₂2]; exact congrArg φ (Subtype.ext h22))
        rw [huEq, hvEq]
      · have huEq : u₁ = v₂ := Prod.ext h12 (by
          rw [hu₁2, hv₂2]; exact congrArg φ (Subtype.ext h12))
        have hvEq : v₁ = u₂ := Prod.ext h21 (by
          rw [hv₁2, hu₂2]; exact congrArg φ (Subtype.ext h21))
        rw [huEq, hvEq, Sym2.eq_swap]

private lemma liftTransversal_injective {b m : ℕ} :
    Function.Injective (@liftTransversal b m) := by
  rintro ⟨G₁, φ₁⟩ ⟨G₂, φ₂⟩ hEq
  have hG : G₁ = G₂ := by
    ext x y
    · constructor
      · intro hx
        have hmem : (x, φ₁ ⟨x, hx⟩) ∈ (liftTransversal ⟨G₂, φ₂⟩).verts :=
          hEq ▸ ⟨hx, rfl⟩
        exact hmem.1
      · intro hx
        have hmem : (x, φ₂ ⟨x, hx⟩) ∈ (liftTransversal ⟨G₁, φ₁⟩).verts :=
          hEq.symm ▸ ⟨hx, rfl⟩
        exact hmem.1
    · constructor
      · intro hxy
        have hx : x ∈ G₁.verts := G₁.edge_vert hxy
        have hy : y ∈ G₁.verts := G₁.edge_vert hxy.symm
        have hadj : (liftTransversal ⟨G₂, φ₂⟩).Adj (x, φ₁ ⟨x, hx⟩) (y, φ₁ ⟨y, hy⟩) :=
          hEq ▸ ⟨hx, hy, rfl, rfl, hxy⟩
        exact hadj.2.2.2.2
      · intro hxy
        have hx : x ∈ G₂.verts := G₂.edge_vert hxy
        have hy : y ∈ G₂.verts := G₂.edge_vert hxy.symm
        have hadj : (liftTransversal ⟨G₁, φ₁⟩).Adj (x, φ₂ ⟨x, hx⟩) (y, φ₂ ⟨y, hy⟩) :=
          hEq.symm ▸ ⟨hx, hy, rfl, rfl, hxy⟩
        exact hadj.2.2.2.2
  subst hG
  congr 1
  funext x
  have hmem : (x.1, φ₁ x) ∈ (liftTransversal ⟨G₁, φ₂⟩).verts := hEq ▸ ⟨x.2, rfl⟩
  exact hmem.2

/-- Counting internal and transversal rainbow copies in a single blow-up step. -/
private lemma blowupProd_rainbowCopyCount_ge {W : Type*} [Fintype W] (H : SimpleGraph W)
    {b m r : ℕ} (ht : 2 ≤ Fintype.card W)
    (c : SimpleGraph.TopEdgeLabeling (Fin b) (Fin r))
    (d : SimpleGraph.TopEdgeLabeling (Fin m) (Fin r)) :
    b * rainbowCopyCount H d + rainbowCopyCount H c * m ^ Fintype.card W ≤
      rainbowCopyCount H (blowupProd c d) := by
  classical
  rw [rainbowCopyCount_eq_card_filter, rainbowCopyCount_eq_card_filter,
    rainbowCopyCount_eq_card_filter]
  let S_prod : Finset (⊤ : SimpleGraph (Fin b × Fin m)).Subgraph :=
    Finset.univ.filter (fun G' => Nonempty (H ≃g G'.coe) ∧ IsRainbow (blowupProd c d) G')
  let S_d : Finset (⊤ : SimpleGraph (Fin m)).Subgraph :=
    Finset.univ.filter (fun G' => Nonempty (H ≃g G'.coe) ∧ IsRainbow d G')
  let S_c : Finset (⊤ : SimpleGraph (Fin b)).Subgraph :=
    Finset.univ.filter (fun G₀ => Nonempty (H ≃g G₀.coe) ∧ IsRainbow c G₀)
  let embedA : Fin b × (⊤ : SimpleGraph (Fin m)).Subgraph →
      (⊤ : SimpleGraph (Fin b × Fin m)).Subgraph :=
    fun p => p.2.map (partEmb p.1).toHom
  let famA : Finset (⊤ : SimpleGraph (Fin b × Fin m)).Subgraph :=
    (Finset.univ ×ˢ S_d).image embedA
  let idxB : Finset (Σ G₀ : (⊤ : SimpleGraph (Fin b)).Subgraph, G₀.verts → Fin m) :=
    S_c.sigma (fun G₀ => (Finset.univ : Finset (G₀.verts → Fin m)))
  let famB : Finset (⊤ : SimpleGraph (Fin b × Fin m)).Subgraph :=
    idxB.image liftTransversal
  have hA_sub : famA ⊆ S_prod := by
    intro G' hG'
    rcases Finset.mem_image.1 hG' with ⟨⟨i, G₁⟩, hmem, rfl⟩
    have hG₁ : G₁ ∈ S_d := (Finset.mem_product.1 hmem).2
    simp only [S_d, mem_filter, mem_univ, true_and] at hG₁
    rcases hG₁ with ⟨⟨φ⟩, hr⟩
    simp only [S_prod, mem_filter, mem_univ, true_and]
    refine ⟨⟨φ.trans (subgraphMapEmbIso (partEmb i) G₁)⟩, ?_⟩
    rw [← isRainbow_pullback_iff (blowupProd c d) (partEmb i) G₁,
      pullback_blowupProd_partEmb]
    exact hr
  have hB_sub : famB ⊆ S_prod := by
    intro G' hG'
    rcases Finset.mem_image.1 hG' with ⟨⟨G₀, φ⟩, hmem, rfl⟩
    have hG₀ : G₀ ∈ S_c := (Finset.mem_sigma.1 hmem).1
    simp only [S_c, mem_filter, mem_univ, true_and] at hG₀
    rcases hG₀ with ⟨⟨ψ⟩, hr⟩
    simp only [S_prod, mem_filter, mem_univ, true_and]
    exact ⟨⟨ψ.trans (liftTransversalIso G₀ φ)⟩, isRainbow_liftTransversal c d G₀ φ hr⟩
  have hA_inj :
      Set.InjOn embedA ((Finset.univ ×ˢ S_d : Finset (Fin b × _)) : Set (Fin b × _)) := by
    rintro ⟨i₁, G₁⟩ h₁ ⟨i₂, G₂⟩ h₂ hEq
    have hG₁ : G₁ ∈ S_d := (Finset.mem_product.1 (Finset.mem_coe.1 h₁)).2
    simp only [S_d, mem_filter, mem_univ, true_and] at hG₁
    rcases hG₁.1 with ⟨ψ⟩
    have hpos : 0 < Fintype.card G₁.verts := by
      rw [← Fintype.card_congr ψ.toEquiv]; omega
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.1 hpos
    have hmem : (i₁, x) ∈ (embedA (i₂, G₂)).verts := hEq ▸ ⟨x, hx, rfl⟩
    rcases hmem with ⟨y, _, hy⟩
    have hi : i₁ = i₂ := (Prod.mk.inj hy).1.symm
    subst hi
    exact Prod.ext rfl (subgraph_map_injective_of_emb (partEmb i₁) hEq)
  have hA_card : famA.card = b * S_d.card := by
    rw [Finset.card_image_of_injOn hA_inj, Finset.card_product, Finset.card_univ,
      Fintype.card_fin]
  have hB_card : famB.card = S_c.card * m ^ Fintype.card W := by
    rw [Finset.card_image_of_injective _ liftTransversal_injective, Finset.card_sigma]
    have hsum : ∀ G₀ ∈ S_c,
        (Finset.univ : Finset (G₀.verts → Fin m)).card = m ^ Fintype.card W := by
      intro G₀ hG₀
      simp only [S_c, mem_filter, mem_univ, true_and] at hG₀
      rcases hG₀.1 with ⟨ψ⟩
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        ← Fintype.card_congr ψ.toEquiv]
    rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul]
  have hdisj : Disjoint famA famB := by
    rw [Finset.disjoint_left]
    intro G' hA hB
    rcases Finset.mem_image.1 hA with ⟨⟨i, G₁⟩, _, rfl⟩
    rcases Finset.mem_image.1 hB with ⟨⟨G₀, φ⟩, hmemB, hEq⟩
    have hG₀ : G₀ ∈ S_c := (Finset.mem_sigma.1 hmemB).1
    simp only [S_c, mem_filter, mem_univ, true_and] at hG₀
    rcases hG₀.1 with ⟨ψ⟩
    have hcard : 1 < Fintype.card G₀.verts := by
      rw [← Fintype.card_congr ψ.toEquiv]; omega
    obtain ⟨a, b', hab⟩ := Fintype.exists_pair_of_one_lt_card hcard
    have ha : (a.1, φ a) ∈ (embedA (i, G₁)).verts := hEq ▸ ⟨a.2, rfl⟩
    have hb' : (b'.1, φ b') ∈ (embedA (i, G₁)).verts := hEq ▸ ⟨b'.2, rfl⟩
    rcases ha with ⟨_, _, haEq⟩
    rcases hb' with ⟨_, _, hbEq⟩
    have ha1 : a.1 = i := (Prod.mk.inj haEq).1.symm
    have hb1 : b'.1 = i := (Prod.mk.inj hbEq).1.symm
    exact hab (Subtype.ext (ha1.trans hb1.symm))
  have hle : (famA ∪ famB).card ≤ S_prod.card :=
    Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
  rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card] at hle
  exact hle

/-- Recurrence for the number of rainbow copies of `H` in the iterated blow-up `iteratedBlowup c k`
when `|V(H)| ≥ 2`. -/
theorem blowup_rainbowCopyCount_recurrence {W : Type*} [Fintype W] (H : SimpleGraph W)
    {b r : ℕ} (ht : 2 ≤ Fintype.card W)
    (c : SimpleGraph.TopEdgeLabeling (Fin b) (Fin r)) (k : ℕ) :
    b * rainbowCopyCount H (iteratedBlowup c k) +
      rainbowCopyCount H c * (b ^ k) ^ Fintype.card W ≤
      rainbowCopyCount H (iteratedBlowup c (k + 1)) := by
  change b * rainbowCopyCount H (iteratedBlowup c k) +
      rainbowCopyCount H c * (b ^ k) ^ Fintype.card W ≤
    rainbowCopyCount H
      (EdgeLabeling.pullback (blowupProd c (iteratedBlowup c k)) (blowupIso b k).symm.toHom)
  rw [rainbowCopyCount_pullback_iso]
  exact blowupProd_rainbowCopyCount_ge H ht c (iteratedBlowup c k)

/-- Closed-form lower bound obtained by solving the blow-up recurrence for `|V(H)| ≥ 2` and
`|V(H)| ≤ b`. -/
theorem blowup_rainbowCopyCount_closed_form {W : Type*} [Fintype W] (H : SimpleGraph W)
    {b r : ℕ} (ht : 2 ≤ Fintype.card W) (htb : Fintype.card W ≤ b)
    (c : SimpleGraph.TopEdgeLabeling (Fin b) (Fin r)) (k : ℕ) :
    ((rainbowCopyCount H c : ℝ) *
      (((b ^ k : ℕ) : ℝ) ^ Fintype.card W - ((b ^ k : ℕ) : ℝ))) /
      ((b : ℝ) ^ Fintype.card W - (b : ℝ)) ≤
      (rainbowCopyCount H (iteratedBlowup c k) : ℝ) := by
  have hb2 : 2 ≤ b := ht.trans htb
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hpow_gt : (b : ℝ) < (b : ℝ) ^ Fintype.card W := by
    simpa [pow_one] using pow_lt_pow_right₀ hb1 (show 1 < Fintype.card W by omega)
  have hden : (0 : ℝ) < (b : ℝ) ^ Fintype.card W - (b : ℝ) := sub_pos.2 hpow_gt
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_one, one_pow, sub_self, mul_zero, zero_div]
    exact Nat.cast_nonneg _
  | succ k ih =>
    have hrec : (b : ℝ) * (rainbowCopyCount H (iteratedBlowup c k) : ℝ) +
        (rainbowCopyCount H c : ℝ) * ((b ^ k : ℕ) : ℝ) ^ Fintype.card W ≤
        (rainbowCopyCount H (iteratedBlowup c (k + 1)) : ℝ) := by
      exact_mod_cast blowup_rainbowCopyCount_recurrence H ht c k
    have hstep : ((rainbowCopyCount H c : ℝ) *
        (((b ^ (k + 1) : ℕ) : ℝ) ^ Fintype.card W - ((b ^ (k + 1) : ℕ) : ℝ))) /
        ((b : ℝ) ^ Fintype.card W - (b : ℝ)) =
        (b : ℝ) * (((rainbowCopyCount H c : ℝ) *
          (((b ^ k : ℕ) : ℝ) ^ Fintype.card W - ((b ^ k : ℕ) : ℝ))) /
          ((b : ℝ) ^ Fintype.card W - (b : ℝ))) +
        (rainbowCopyCount H c : ℝ) * ((b ^ k : ℕ) : ℝ) ^ Fintype.card W := by
      have hne : (b : ℝ) ^ Fintype.card W - (b : ℝ) ≠ 0 := hden.ne'
      field_simp [hne]
      push_cast
      rw [pow_succ, mul_pow]
      ring
    rw [hstep]
    have hmul : (b : ℝ) * (((rainbowCopyCount H c : ℝ) *
        (((b ^ k : ℕ) : ℝ) ^ Fintype.card W - ((b ^ k : ℕ) : ℝ))) /
        ((b : ℝ) ^ Fintype.card W - (b : ℝ))) ≤
        (b : ℝ) * (rainbowCopyCount H (iteratedBlowup c k) : ℝ) :=
      mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg b)
    linarith

/-- Asymptotic form of the blow-up lower bound on rainbow copies of `H` in `iteratedBlowup c k`. -/
theorem blowup_rainbowCopyCount_asymptotic {W : Type*} [Fintype W] (H : SimpleGraph W)
    {b r : ℕ} (ht : 2 ≤ Fintype.card W) (htb : Fintype.card W ≤ b)
    (c : SimpleGraph.TopEdgeLabeling (Fin b) (Fin r)) :
    ∃ g : ℕ → ℝ,
      g =O[Filter.atTop] (fun k : ℕ => ((b ^ k : ℕ) : ℝ) ^ (Fintype.card W - 1)) ∧
      ∀ k : ℕ,
        (rainbowCopyCount H c : ℝ) / ((b : ℝ) ^ Fintype.card W - (b : ℝ)) *
          ((b ^ k : ℕ) : ℝ) ^ Fintype.card W + g k ≤
        (rainbowCopyCount H (iteratedBlowup c k) : ℝ) := by
  let C : ℝ := (rainbowCopyCount H c : ℝ) / ((b : ℝ) ^ Fintype.card W - (b : ℝ))
  refine ⟨fun k => -(C * ((b ^ k : ℕ) : ℝ)), ?_, ?_⟩
  · refine Asymptotics.IsBigO.of_bound |C| (Filter.Eventually.of_forall fun k => ?_)
    have hbpos : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
    have hbk1 : (1 : ℝ) ≤ ((b ^ k : ℕ) : ℝ) := by exact_mod_cast hbpos
    have hpow : ((b ^ k : ℕ) : ℝ) ≤ ((b ^ k : ℕ) : ℝ) ^ (Fintype.card W - 1) :=
      le_self_pow₀ hbk1 (by omega)
    have hbk_abs : |((b ^ k : ℕ) : ℝ)| = ((b ^ k : ℕ) : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    have hpow_abs : |((b ^ k : ℕ) : ℝ) ^ (Fintype.card W - 1)| =
        ((b ^ k : ℕ) : ℝ) ^ (Fintype.card W - 1) :=
      abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_neg, abs_mul, hbk_abs, hpow_abs]
    exact mul_le_mul_of_nonneg_left hpow (abs_nonneg C)
  · intro k
    have hcf := blowup_rainbowCopyCount_closed_form H ht htb c k
    have heq : C * ((b ^ k : ℕ) : ℝ) ^ Fintype.card W + -(C * ((b ^ k : ℕ) : ℝ)) =
        ((rainbowCopyCount H c : ℝ) *
          (((b ^ k : ℕ) : ℝ) ^ Fintype.card W - ((b ^ k : ℕ) : ℝ))) /
        ((b : ℝ) ^ Fintype.card W - (b : ℝ)) := by
      dsimp only [C]
      ring
    rw [heq]
    exact hcf

/-! ### Asymptotics of Expected Rainbow Copies in a Random Coloring -/

/-- Every finite graph has a positive finite number of automorphisms. -/
private lemma natCard_aut_pos {W : Type*} [Finite W] (H : SimpleGraph W) :
    0 < Nat.card (H ≃g H) := by
  have : Finite (H ≃g H) :=
    Finite.of_injective (fun φ : H ≃g H => φ.toEquiv)
      (fun _ _ h => by ext x; exact congrArg (· x) h)
  have : Nonempty (H ≃g H) := ⟨SimpleGraph.Iso.refl⟩
  exact Nat.card_pos

/-- Elementary error bound `|n.descFactorial t - n^t| ≤ C * n^(t - 1)` for `n ≥ t`. -/
private lemma exists_descFactorial_sub_pow_bound (t : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, t ≤ n →
      |(n.descFactorial t : ℝ) - (n : ℝ) ^ t| ≤ C * (n : ℝ) ^ (t - 1) := by
  induction t with
  | zero =>
    exact ⟨0, le_rfl, fun n _ => by simp⟩
  | succ t ih =>
    cases t with
    | zero =>
      exact ⟨0, le_rfl, fun n _ => by simp⟩
    | succ t' =>
      rcases ih with ⟨C, hC0, hC⟩
      refine ⟨C + (t' + 1 : ℕ), by positivity, fun n hn => ?_⟩
      have htn : t' + 1 ≤ n := by omega
      have hsub : ((n - (t' + 1) : ℕ) : ℝ) = (n : ℝ) - ((t' + 1 : ℕ) : ℝ) :=
        Nat.cast_sub htn
      have hdesc : (n.descFactorial (t' + 2) : ℝ) - (n : ℝ) ^ (t' + 2) =
          (n : ℝ) * ((n.descFactorial (t' + 1) : ℝ) - (n : ℝ) ^ (t' + 1)) -
          ((t' + 1 : ℕ) : ℝ) * (n.descFactorial (t' + 1) : ℝ) := by
        rw [Nat.descFactorial_succ, Nat.cast_mul, hsub, pow_succ']
        ring
      rw [hdesc]
      have htri := abs_sub
        ((n : ℝ) * ((n.descFactorial (t' + 1) : ℝ) - (n : ℝ) ^ (t' + 1)))
        (((t' + 1 : ℕ) : ℝ) * (n.descFactorial (t' + 1) : ℝ))
      have hle_pow : (n.descFactorial (t' + 1) : ℝ) ≤ (n : ℝ) ^ (t' + 1) := by
        exact_mod_cast Nat.descFactorial_le_pow n (t' + 1)
      have hih := hC n htn
      simp only [Nat.add_sub_cancel] at hih ⊢
      have habs1 : |(n : ℝ) * ((n.descFactorial (t' + 1) : ℝ) - (n : ℝ) ^ (t' + 1))| =
          (n : ℝ) * |(n.descFactorial (t' + 1) : ℝ) - (n : ℝ) ^ (t' + 1)| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      have habs2 : |((t' + 1 : ℕ) : ℝ) * (n.descFactorial (t' + 1) : ℝ)| =
          ((t' + 1 : ℕ) : ℝ) * (n.descFactorial (t' + 1) : ℝ) :=
        abs_of_nonneg (by positivity)
      calc |(n : ℝ) * ((n.descFactorial (t' + 1) : ℝ) - (n : ℝ) ^ (t' + 1)) -
              ((t' + 1 : ℕ) : ℝ) * (n.descFactorial (t' + 1) : ℝ)|
          ≤ |(n : ℝ) * ((n.descFactorial (t' + 1) : ℝ) - (n : ℝ) ^ (t' + 1))| +
              |((t' + 1 : ℕ) : ℝ) * (n.descFactorial (t' + 1) : ℝ)| := htri
        _ = (n : ℝ) * |(n.descFactorial (t' + 1) : ℝ) - (n : ℝ) ^ (t' + 1)| +
              ((t' + 1 : ℕ) : ℝ) * (n.descFactorial (t' + 1) : ℝ) := by
            rw [habs1, habs2]
        _ ≤ (n : ℝ) * (C * (n : ℝ) ^ t') +
              ((t' + 1 : ℕ) : ℝ) * (n : ℝ) ^ (t' + 1) := by
            gcongr
        _ = (C + ((t' + 1 : ℕ) : ℝ)) * (n : ℝ) ^ (t' + 1) := by
            rw [pow_succ']
            ring

/-- Asymptotic formula for the expected number of rainbow copies of `H` in a uniformly random
`r`-coloring of `K_n`. -/
theorem expected_rainbow_copies_asymptotic {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (r : ℕ) :
    (fun n : ℕ =>
      (((⊤ : SimpleGraph (Fin n)).copyCount H : ℝ) * expectedRainbowProp H r) -
      (expectedRainbowProp H r / (Nat.card (H ≃g H) : ℝ)) * (n : ℝ) ^ Fintype.card W)
      =O[Filter.atTop] (fun n : ℕ => (n : ℝ) ^ (Fintype.card W - 1)) := by
  have hautPos : (0 : ℝ) < (Nat.card (H ≃g H) : ℝ) := by
    exact_mod_cast natCard_aut_pos H
  obtain ⟨C, _, hC⟩ := exists_descFactorial_sub_pow_bound (Fintype.card W)
  refine Asymptotics.IsBigO.of_bound
    (|expectedRainbowProp H r / (Nat.card (H ≃g H) : ℝ)| * C) ?_
  rw [Filter.eventually_atTop]
  refine ⟨Fintype.card W, fun n hn => ?_⟩
  have hcopy : ((⊤ : SimpleGraph (Fin n)).copyCount H : ℝ) =
      (n.descFactorial (Fintype.card W) : ℝ) / (Nat.card (H ≃g H) : ℝ) := by
    have hmul : ((⊤ : SimpleGraph (Fin n)).copyCount H : ℝ) * (Nat.card (H ≃g H) : ℝ) =
        (n.descFactorial (Fintype.card W) : ℝ) := by
      exact_mod_cast copyCount_top_mul_natCard_aut H n
    exact eq_div_of_mul_eq hautPos.ne' hmul
  have hpow_abs : |(n : ℝ) ^ (Fintype.card W - 1)| = (n : ℝ) ^ (Fintype.card W - 1) :=
    abs_of_nonneg (pow_nonneg (Nat.cast_nonneg n) _)
  rw [hcopy, Real.norm_eq_abs, Real.norm_eq_abs, hpow_abs]
  have hfac : (n.descFactorial (Fintype.card W) : ℝ) / (Nat.card (H ≃g H) : ℝ) *
        expectedRainbowProp H r -
      expectedRainbowProp H r / (Nat.card (H ≃g H) : ℝ) * (n : ℝ) ^ Fintype.card W =
      (expectedRainbowProp H r / (Nat.card (H ≃g H) : ℝ)) *
        ((n.descFactorial (Fintype.card W) : ℝ) - (n : ℝ) ^ Fintype.card W) := by
    ring
  rw [hfac, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hC n hn) (abs_nonneg _)

/-! ### Blow-up Criterion for Rainbow-uncommonness -/

private lemma le_choose_two_succ_nat (r : ℕ) (hr : 1 ≤ r) : r ≤ (r + 1).choose 2 := by
  rw [Nat.choose_two_right]
  have hsub : r + 1 - 1 = r := by omega
  rw [hsub]
  have hmul : 2 * r ≤ (r + 1) * r := Nat.mul_le_mul_right r (by omega)
  omega

/-- Blow-up criterion for rainbow-uncommonness: if an `r`-coloring of `K_b` has strictly more
rainbow copies of `H` than `b (b^(|V(H)| - 1) - 1) * r.choose e * e! / (|Aut(H)| r^e)`, then `H`
is `r`-rainbow-uncommon. -/
theorem isRainbowUncommon_of_blowup_criterion {W : Type*} [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] {b r : ℕ}
    (ht : 2 ≤ Fintype.card W) (htb : Fintype.card W ≤ b) (hr : 1 ≤ r)
    (c : SimpleGraph.TopEdgeLabeling (Fin b) (Fin r))
    (hcrit :
      ((b : ℝ) * ((b : ℝ) ^ (Fintype.card W - 1) - 1) *
        ((r.choose H.edgeFinset.card * H.edgeFinset.card.factorial : ℕ) : ℝ)) /
        ((Nat.card (H ≃g H) : ℝ) * (r : ℝ) ^ H.edgeFinset.card) <
        (rainbowCopyCount H c : ℝ)) :
    IsRainbowUncommon H r := by
  apply isRainbowUncommon_of_expectedRainbowProp_lt H
  have hb2 : 2 ≤ b := ht.trans htb
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (show 1 < b by omega)
  have hpow_gt : (b : ℝ) < (b : ℝ) ^ Fintype.card W := by
    simpa [pow_one] using pow_lt_pow_right₀ hb1 (show 1 < Fintype.card W by omega)
  have hden : (0 : ℝ) < (b : ℝ) ^ Fintype.card W - (b : ℝ) := sub_pos.2 hpow_gt
  have hautPos : (0 : ℝ) < (Nat.card (H ≃g H) : ℝ) := by
    exact_mod_cast natCard_aut_pos H
  have hrePos : (0 : ℝ) < (r : ℝ) ^ H.edgeFinset.card := by
    have : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
    positivity
  have hbfac : (b : ℝ) * ((b : ℝ) ^ (Fintype.card W - 1) - 1) =
      (b : ℝ) ^ Fintype.card W - (b : ℝ) := by
    have h1 : (b : ℝ) * (b : ℝ) ^ (Fintype.card W - 1) = (b : ℝ) ^ Fintype.card W := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ Fintype.card W)]
    linarith
  let L : ℝ := (rainbowCopyCount H c : ℝ) * (Nat.card (H ≃g H) : ℝ) /
    ((b : ℝ) ^ Fintype.card W - (b : ℝ))
  have hL_gt : expectedRainbowProp H r < L := by
    rw [expectedRainbowProp_def]
    dsimp only [L]
    rw [div_lt_div_iff₀ hrePos hden]
    rw [hbfac] at hcrit
    have hmul : ((b : ℝ) ^ Fintype.card W - (b : ℝ)) *
        ((r.choose H.edgeFinset.card * H.edgeFinset.card.factorial : ℕ) : ℝ) <
        (rainbowCopyCount H c : ℝ) *
        ((Nat.card (H ≃g H) : ℝ) * (r : ℝ) ^ H.edgeFinset.card) :=
      (div_lt_iff₀ (mul_pos hautPos hrePos)).1 hcrit
    linarith
  suffices hL_le : L ≤ rainbowMultiplicityConst H r from lt_of_lt_of_le hL_gt hL_le
  have hpow_tend : Tendsto (fun k : ℕ => b ^ k) atTop atTop := by
    refine tendsto_atTop_mono (fun k : ℕ => ?_) tendsto_id
    calc k ≤ 2 ^ k := Nat.le_of_lt Nat.lt_two_pow_self
      _ ≤ b ^ k := Nat.pow_le_pow_left hb2 k
  have hfrac_tend : Tendsto (fun k : ℕ => rainbowMultiplicityFrac H (b ^ k) r) atTop
      (𝓝 (rainbowMultiplicityConst H r)) :=
    (tendsto_rainbowMultiplicityFrac H hr).comp hpow_tend
  let q : ℝ := ((b : ℝ) ^ (Fintype.card W - 1))⁻¹
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    dsimp only [q]
    have h1 : (1 : ℝ) < (b : ℝ) ^ (Fintype.card W - 1) :=
      one_lt_pow₀ hb1 (by omega)
    exact inv_lt_one_of_one_lt₀ h1
  have hlow_tend : Tendsto (fun k : ℕ => L * (1 - q ^ k)) atTop (𝓝 L) := by
    have hq_tend : Tendsto (fun k : ℕ => q ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub hq_tend).const_mul L
    simpa using h1
  refine le_of_tendsto_of_tendsto hlow_tend hfrac_tend ?_
  rw [Filter.EventuallyLE, Filter.eventually_atTop]
  refine ⟨max (Fintype.card W) (r + 1), fun k hk => ?_⟩
  have hbk_ge : k ≤ b ^ k :=
    (Nat.le_of_lt Nat.lt_two_pow_self).trans (Nat.pow_le_pow_left hb2 k)
  have hbkW : Fintype.card W ≤ b ^ k := (le_max_left _ _).trans (hk.trans hbk_ge)
  have hbkr : r ≤ (b ^ k).choose 2 :=
    (le_choose_two_succ_nat r hr).trans
      (Nat.choose_le_choose 2 ((le_max_right _ _).trans (hk.trans hbk_ge)))
  rw [rainbowMultiplicityFrac_def, maxRainbowCopies_eq_maxRainbowCopiesAll H hbkr]
  have hcopyPos : (0 : ℝ) < ((⊤ : SimpleGraph (Fin (b ^ k))).copyCount H : ℝ) := by
    exact_mod_cast copyCount_top_pos H hbkW
  have hbkPos : (0 : ℝ) < ((b ^ k : ℕ) : ℝ) ^ Fintype.card W := by
    have : 0 < b ^ k := Nat.pow_pos (by omega)
    positivity
  have hcopy_le : ((⊤ : SimpleGraph (Fin (b ^ k))).copyCount H : ℝ) ≤
      ((b ^ k : ℕ) : ℝ) ^ Fintype.card W / (Nat.card (H ≃g H) : ℝ) := by
    have hmul : ((⊤ : SimpleGraph (Fin (b ^ k))).copyCount H : ℝ) *
        (Nat.card (H ≃g H) : ℝ) = ((b ^ k).descFactorial (Fintype.card W) : ℝ) := by
      exact_mod_cast copyCount_top_mul_natCard_aut H (b ^ k)
    have hle_desc : ((b ^ k).descFactorial (Fintype.card W) : ℝ) ≤
        ((b ^ k : ℕ) : ℝ) ^ Fintype.card W := by
      exact_mod_cast Nat.descFactorial_le_pow (b ^ k) (Fintype.card W)
    rw [le_div_iff₀ hautPos, hmul]
    exact hle_desc
  have hnum_ge : ((rainbowCopyCount H c : ℝ) *
      (((b ^ k : ℕ) : ℝ) ^ Fintype.card W - ((b ^ k : ℕ) : ℝ))) /
      ((b : ℝ) ^ Fintype.card W - (b : ℝ)) ≤
      (maxRainbowCopiesAll H (b ^ k) r : ℝ) := by
    have hcf := blowup_rainbowCopyCount_closed_form H ht htb c k
    have hleM : (rainbowCopyCount H (iteratedBlowup c k) : ℝ) ≤
        (maxRainbowCopiesAll H (b ^ k) r : ℝ) := by
      exact_mod_cast rainbowCopyCount_le_maxRainbowCopiesAll H (iteratedBlowup c k)
    exact hcf.trans hleM
  have hnum_nonneg : 0 ≤ ((rainbowCopyCount H c : ℝ) *
      (((b ^ k : ℕ) : ℝ) ^ Fintype.card W - ((b ^ k : ℕ) : ℝ))) /
      ((b : ℝ) ^ Fintype.card W - (b : ℝ)) := by
    have hbk1 : (1 : ℝ) ≤ ((b ^ k : ℕ) : ℝ) := by
      exact_mod_cast Nat.one_le_pow k b (by omega)
    have hsub : 0 ≤ ((b ^ k : ℕ) : ℝ) ^ Fintype.card W - ((b ^ k : ℕ) : ℝ) :=
      sub_nonneg.2 (le_self_pow₀ hbk1 (by omega))
    exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) hsub) hden.le
  have hdiv_ge : (((rainbowCopyCount H c : ℝ) *
      (((b ^ k : ℕ) : ℝ) ^ Fintype.card W - ((b ^ k : ℕ) : ℝ))) /
      ((b : ℝ) ^ Fintype.card W - (b : ℝ))) /
      (((b ^ k : ℕ) : ℝ) ^ Fintype.card W / (Nat.card (H ≃g H) : ℝ)) ≤
      (maxRainbowCopiesAll H (b ^ k) r : ℝ) /
      ((⊤ : SimpleGraph (Fin (b ^ k))).copyCount H : ℝ) := by
    calc (((rainbowCopyCount H c : ℝ) *
            (((b ^ k : ℕ) : ℝ) ^ Fintype.card W - ((b ^ k : ℕ) : ℝ))) /
            ((b : ℝ) ^ Fintype.card W - (b : ℝ))) /
          (((b ^ k : ℕ) : ℝ) ^ Fintype.card W / (Nat.card (H ≃g H) : ℝ))
        ≤ (((rainbowCopyCount H c : ℝ) *
            (((b ^ k : ℕ) : ℝ) ^ Fintype.card W - ((b ^ k : ℕ) : ℝ))) /
            ((b : ℝ) ^ Fintype.card W - (b : ℝ))) /
          ((⊤ : SimpleGraph (Fin (b ^ k))).copyCount H : ℝ) :=
            div_le_div_of_nonneg_left hnum_nonneg hcopyPos hcopy_le
      _ ≤ (maxRainbowCopiesAll H (b ^ k) r : ℝ) /
          ((⊤ : SimpleGraph (Fin (b ^ k))).copyCount H : ℝ) :=
            div_le_div_of_nonneg_right hnum_ge hcopyPos.le
  have hlhs_eq : L * (1 - q ^ k) =
      (((rainbowCopyCount H c : ℝ) *
        (((b ^ k : ℕ) : ℝ) ^ Fintype.card W - ((b ^ k : ℕ) : ℝ))) /
        ((b : ℝ) ^ Fintype.card W - (b : ℝ))) /
      (((b ^ k : ℕ) : ℝ) ^ Fintype.card W / (Nat.card (H ≃g H) : ℝ)) := by
    have hqpow : q ^ k = ((b ^ k : ℕ) : ℝ) / ((b ^ k : ℕ) : ℝ) ^ Fintype.card W := by
      dsimp only [q]
      rw [inv_pow, inv_eq_one_div, Nat.cast_pow, ← pow_mul, ← pow_mul]
      have hne0 : (b : ℝ) ^ k ≠ 0 := by positivity
      have hmul_sub : k * Fintype.card W = k + (Fintype.card W - 1) * k := by
        have h1 : 1 + (Fintype.card W - 1) = Fintype.card W := by omega
        calc k * Fintype.card W = Fintype.card W * k := mul_comm _ _
          _ = (1 + (Fintype.card W - 1)) * k := by rw [h1]
          _ = k + (Fintype.card W - 1) * k := by ring
      rw [hmul_sub, pow_add, div_mul_eq_div_div, div_self hne0]
    rw [hqpow]
    dsimp only [L]
    have hden_ne : (b : ℝ) ^ Fintype.card W - (b : ℝ) ≠ 0 := hden.ne'
    have hbk_ne : ((b ^ k : ℕ) : ℝ) ^ Fintype.card W ≠ 0 := hbkPos.ne'
    have haut_ne : (Nat.card (H ≃g H) : ℝ) ≠ 0 := hautPos.ne'
    field_simp [hden_ne, hbk_ne, haut_ne]
  rw [hlhs_eq]
  exact hdiv_ge

/-! ### Injective Base Colorings and the Erdős–Hajnal / De Silva Theorem -/

/-- If `b.choose 2 ≤ r` and the blow-up criterion holds with `rainbowCopyCount K_t c = b.choose t`
for an injective coloring of `K_b`, then `K_t` is `r`-rainbow-uncommon. -/
theorem isRainbowUncommon_completeGraph_of_injective_bound {t b r : ℕ}
    (ht : 3 ≤ t) (htb : t ≤ b) (hbr : b.choose 2 ≤ r)
    (hcrit :
      ((b : ℝ) * ((b : ℝ) ^ (t - 1) - 1) *
        ((r.choose (t.choose 2) * (t.choose 2).factorial : ℕ) : ℝ)) /
        ((t.factorial : ℝ) * (r : ℝ) ^ (t.choose 2)) <
        (b.choose t : ℝ)) :
    IsRainbowUncommon (⊤ : SimpleGraph (Fin t)) r := by
  have hr : 1 ≤ r := by
    have h3 : 3 ≤ b.choose 2 := by
      have : (3 : ℕ).choose 2 ≤ b.choose 2 := Nat.choose_le_choose 2 (by omega)
      norm_num at this
      exact this
    omega
  let e : (⊤ : SimpleGraph (Fin b)).edgeSet ≃ Fin (b.choose 2) :=
    Fintype.equivFinOfCardEq (card_edgeSet_top b)
  let c : SimpleGraph.TopEdgeLabeling (Fin b) (Fin r) :=
    fun x => Fin.castLE hbr (e x)
  have hc_inj : Function.Injective c := (Fin.castLE_injective hbr).comp e.injective
  have hcnt : rainbowCopyCount (⊤ : SimpleGraph (Fin t)) c = b.choose t := by
    rw [rainbowCopyCount_eq_copyCount_of_injective _ hc_inj, copyCount_top_completeGraph]
  apply isRainbowUncommon_of_blowup_criterion (⊤ : SimpleGraph (Fin t))
    (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; exact htb) hr c
  simpa only [Fintype.card_fin, card_edgeFinset_top, natCard_iso_top, hcnt] using hcrit

private lemma factorial_add_le_factorial_mul_pow (a k : ℕ) :
    (a + k).factorial ≤ a.factorial * (a + k) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : a + (k + 1) = (a + k) + 1 := by omega
    rw [hstep, Nat.factorial_succ, pow_succ']
    calc ((a + k) + 1) * (a + k).factorial
        ≤ ((a + k) + 1) * (a.factorial * (a + k) ^ k) :=
          Nat.mul_le_mul_left _ ih
      _ ≤ ((a + k) + 1) * (a.factorial * ((a + k) + 1) ^ k) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) k))
      _ = a.factorial * (((a + k) + 1) * ((a + k) + 1) ^ k) := by ring

/-- The complete graph `K_t` is `(t.choose 2)`-rainbow-uncommon for all `t ≥ 3`. -/
theorem theorem_erdosHajnal_deSilva {t : ℕ} (ht : 3 ≤ t) :
    IsRainbowUncommon (⊤ : SimpleGraph (Fin t)) (t.choose 2) := by
  apply isRainbowUncommon_completeGraph_of_injective_bound ht le_rfl le_rfl
  set e : ℕ := t.choose 2
  have hte : t ≤ e := by
    dsimp only [e]
    rw [Nat.choose_two_right]
    have hmul : 2 * t ≤ t * (t - 1) := by
      have : 2 ≤ t - 1 := by omega
      calc 2 * t = t * 2 := mul_comm _ _
        _ ≤ t * (t - 1) := Nat.mul_le_mul_left t this
    omega
  have hePos : 0 < e := by omega
  have hfac_nat : e.factorial ≤ t.factorial * e ^ (e - t) := by
    have h := factorial_add_le_factorial_mul_pow t (e - t)
    rwa [Nat.add_sub_of_le hte] at h
  have hpow_nat : t ^ t * e.factorial ≤ t.factorial * e ^ e := by
    calc t ^ t * e.factorial
        ≤ e ^ t * (t.factorial * e ^ (e - t)) :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hte t) hfac_nat
      _ = t.factorial * (e ^ t * e ^ (e - t)) := by ring
      _ = t.factorial * e ^ (t + (e - t)) := by rw [pow_add]
      _ = t.factorial * e ^ e := by rw [Nat.add_sub_of_le hte]
  have hpow_real : (t : ℝ) ^ t * (e.factorial : ℝ) ≤ (t.factorial : ℝ) * (e : ℝ) ^ e := by
    exact_mod_cast hpow_nat
  have htfac : (0 : ℝ) < (t.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos t
  have hefac : (0 : ℝ) < (e.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos e
  have hepow : (0 : ℝ) < (e : ℝ) ^ e := by
    have : (0 : ℝ) < (e : ℝ) := by exact_mod_cast hePos
    positivity
  have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have htpow : (t : ℝ) * ((t : ℝ) ^ (t - 1) - 1) = (t : ℝ) ^ t - (t : ℝ) := by
    have h1 : (t : ℝ) * (t : ℝ) ^ (t - 1) = (t : ℝ) ^ t := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ t)]
    linarith
  rw [Nat.choose_self, one_mul, Nat.choose_self, Nat.cast_one,
    div_lt_one (mul_pos htfac hepow), htpow]
  have hlt : ((t : ℝ) ^ t - (t : ℝ)) * (e.factorial : ℝ) < (t : ℝ) ^ t * (e.factorial : ℝ) := by
    nlinarith
  exact lt_of_lt_of_le hlt hpow_real

end

end Papers.arxiv_2403_04055
