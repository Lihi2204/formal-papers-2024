module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Yuan, Shengyu Zhang, "Full
   Characterization of the Depth Overhead for Quantum Circuit Compilation with Arbitrary Qubit
   Connectivity Constraint", arXiv:2402.02403, https://arxiv.org/abs/2402.02403, DOI:
   https://doi.org/10.22331/q-2025-05-28-1757. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_02403.Reduction
public import Papers.arxiv_2402_02403.Involution

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Brick Wall Graph Routing (Theorem 9)

This module formalizes Section 4 (part 3) of arXiv:2402.02403:

* `BrickwallVertex n₁ n₂ b₁ b₂` and `brickwallGraph n₁ n₂ b₁ b₂`: the
  `(n₁, n₂, b₁, b₂)`-brick wall graph (`Brickwall_{n₁, n₂}^{b₁, b₂}`, Fig. 2; IBM heavy-hex
  corresponds to `b₁ = 3, b₂ = 5`), with `(n₁ + 1) * (n₂ * (b₂ - 1) + 1)` black vertices on the
  horizontal grid rows and `b₁ - 2` red vertices subdividing each staggered vertical wall.
* `brickwallGraph_connected`: connectivity for `1 ≤ n₁, 1 ≤ n₂, 2 ≤ b₁, 3 ≤ b₂, Odd b₂`.
* **Eq. (`eq:brackwall-black`)** `routingDist_brickwall_black`: any permutation supported on black
  vertices has routing distance `≤ 30 * (b₁ + b₂) * (n₁ + b₂ * n₂)` (reducing to 2D grid routing
  on `P_{n₁ + 1} □ P_{n₂ * (b₂ - 1) + 1}` via four pairwise vertex-disjoint C-path families).
* **Theorem 9** `routingNumber_brickwall_le`: for all `1 ≤ n₁, 1 ≤ n₂, 2 ≤ b₁, 3 ≤ b₂, b₁ < b₂`
  with `Odd b₂`,
  `rt(Brickwall_{n₁, n₂}^{b₁, b₂}) ≤ 1260 * (b₁ + b₂) * (n₁ + b₂ * n₂)`
  (proving `rt(Brickwall_{n₁, n₂}^{b₁, b₂}) = O((b₁ + b₂)(n₁ + b₂ * n₂))`).
-/

public section

namespace Papers.arxiv_2402_02403

open SimpleGraph Finset

/-! ### General Disjoint-Path Routing Helper -/

/-- If `segs` is a list of pairwise vertex-disjoint injective paths of at most `M` vertices each
and `σ : Equiv.Perm V` preserves each path's vertex set and fixes all vertices outside their union,
then `routingDist G σ ≤ M`. -/
theorem routingDist_le_of_disjoint_paths {V : Type*} {G : SimpleGraph V} {M : ℕ}
    (segs : List (Σ L : ℕ, {φ : pathGraph (L + 1) →g G // Function.Injective φ}))
    (hlen : ∀ s ∈ segs, s.1 + 1 ≤ M)
    (hdisj : segs.Pairwise fun s₁ s₂ ↦ Disjoint (Set.range s₁.2.1) (Set.range s₂.2.1))
    (σ : Equiv.Perm V)
    (hpres : ∀ s ∈ segs, ∀ w : Fin (s.1 + 1), σ (s.2.1 w) ∈ Set.range s.2.1)
    (hfix : ∀ v : V, (∀ s ∈ segs, v ∉ Set.range s.2.1) → σ v = v) :
    routingDist G σ ≤ M := by
  classical
  have hseg_prot : ∀ s ∈ segs,
      ∃ p : RoutingProtocol G,
        p.length ≤ M ∧
        (∀ step ∈ p, step.support ⊆ Set.range s.2.1) ∧
        (∀ v, v ∉ Set.range s.2.1 → RoutingProtocol.perm p v = v) ∧
        (∀ w : Fin (s.1 + 1), RoutingProtocol.perm p (s.2.1 w) = σ (s.2.1 w)) := by
    intro s hs
    have hM := hlen s hs
    let f : Fin (s.1 + 1) → Fin (s.1 + 1) := fun w ↦ (hpres s hs w).choose
    have hf_spec : ∀ w, s.2.1 (f w) = σ (s.2.1 w) := fun w ↦ (hpres s hs w).choose_spec
    have hf_inj : Function.Injective f := by
      intro w₁ w₂ h
      exact s.2.2 (σ.injective ((hf_spec w₁).symm.trans ((congrArg s.2.1 h).trans (hf_spec w₂))))
    let σs : Equiv.Perm (Fin (s.1 + 1)) :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
    have hσs : ∀ w, s.2.1 (σs w) = σ (s.2.1 w) := hf_spec
    obtain ⟨p₀, hp₀_len, hp₀_perm⟩ := exists_protocol_eq_routingDist_of_connected
      (pathGraph_connected (n := s.1 + 1) (by omega)) σs
    have hdist : p₀.length ≤ M :=
      (hp₀_len ▸ (routingDist_le_routingNumber _ σs).trans (routingNumber_pathGraph_le _)).trans hM
    obtain ⟨q, hq_len, hq_out, hq_on, hq_fix⟩ := lift_protocol_along_hom s.2.1 s.2.2 p₀
    refine ⟨q, by omega, ?_, hq_fix, fun w ↦ ?_⟩
    · intro step hstep v hv
      by_contra hnot
      exact (MatchingStep.mem_support_iff step).mp hv (hq_out step hstep v hnot)
    · rw [hq_on w, hp₀_perm, hσs w]
  have hfold : ∀ (ls : List (Σ L : ℕ, {φ : pathGraph (L + 1) →g G // Function.Injective φ})),
      (∀ s ∈ ls, s ∈ segs) →
      (ls.Pairwise fun s₁ s₂ ↦ Disjoint (Set.range s₁.2.1) (Set.range s₂.2.1)) →
      ∃ p : RoutingProtocol G,
        p.length ≤ M ∧
        (∀ step ∈ p, step.support ⊆ ⋃ s ∈ ls, Set.range s.2.1) ∧
        (∀ v, (∀ s ∈ ls, v ∉ Set.range s.2.1) → RoutingProtocol.perm p v = v) ∧
        (∀ s ∈ ls, ∀ w : Fin (s.1 + 1), RoutingProtocol.perm p (s.2.1 w) = σ (s.2.1 w)) := by
    intro ls
    induction ls with
    | nil =>
      intro _ _
      exact ⟨[], Nat.zero_le _, (fun _ h ↦ nomatch h), fun _ _ ↦ by simp, fun _ h ↦ nomatch h⟩
    | cons s rest ih =>
      intro hsub hpw
      rcases List.pairwise_cons.mp hpw with ⟨hs_d, hrest_pw⟩
      obtain ⟨p₁, hl₁, hs₁, hf₁, ho₁⟩ := hseg_prot s (hsub s List.mem_cons_self)
      obtain ⟨p₂, hl₂, hs₂, hf₂, ho₂⟩ :=
        ih (fun t ht ↦ hsub t (List.mem_cons_of_mem _ ht)) hrest_pw
      have hdisj_sr : Disjoint (Set.range s.2.1) (⋃ t ∈ rest, Set.range t.2.1) := by
        rw [Set.disjoint_left]
        intro x hx1 hx2
        simp only [Set.mem_iUnion] at hx2
        rcases hx2 with ⟨t, ht, hxt⟩
        exact Set.disjoint_left.mp (hs_d t ht) hx1 hxt
      obtain ⟨p, hplen, hpsupp, hpperm⟩ := mergeDisjoint_protocols hdisj_sr p₁ p₂ hs₁ hs₂
      refine ⟨p, by rw [hplen]; exact max_le hl₁ hl₂, ?_, ?_, ?_⟩
      · intro step hstep
        refine (hpsupp step hstep).trans ?_
        intro x hx
        simp only [Set.mem_union, Set.mem_iUnion, List.mem_cons] at hx ⊢
        rcases hx with h | ⟨t, ht, hxt⟩
        · exact ⟨s, Or.inl rfl, h⟩
        · exact ⟨t, Or.inr ht, hxt⟩
      · intro v hv
        rw [hpperm, Equiv.Perm.mul_apply,
          hf₂ v (fun t ht ↦ hv t (List.mem_cons_of_mem _ ht)),
          hf₁ v (hv s List.mem_cons_self)]
      · intro t ht w
        rcases List.mem_cons.mp ht with rfl | htail
        · have hnot_rest : ∀ u ∈ rest, t.2.1 w ∉ Set.range u.2.1 := fun u hu hmem ↦
            Set.disjoint_left.mp (hs_d u hu) ⟨w, rfl⟩ hmem
          rw [hpperm, Equiv.Perm.mul_apply, hf₂ _ hnot_rest, ho₁ w]
        · have hmem_rest : RoutingProtocol.perm p₂ (t.2.1 w) ∈ Set.range t.2.1 := by
            rw [ho₂ t htail w]
            exact hpres t (hsub t (List.mem_cons_of_mem _ htail)) w
          have hnot_s : RoutingProtocol.perm p₂ (t.2.1 w) ∉ Set.range s.2.1 :=
            Set.disjoint_right.mp (hs_d t htail) hmem_rest
          rw [hpperm, Equiv.Perm.mul_apply, hf₁ _ hnot_s, ho₂ t htail w]
  obtain ⟨p, hplen, _, hpfix, hpon⟩ := hfold segs (fun _ h ↦ h) hdisj
  have hp_eq : RoutingProtocol.perm p = σ := by
    ext v
    by_cases hex : ∃ s ∈ segs, v ∈ Set.range s.2.1
    · rcases hex with ⟨s, hs, ⟨w, rfl⟩⟩
      exact hpon s hs w
    · push Not at hex
      rw [hpfix v hex, hfix v hex]
  exact (routingDist_le_of_protocol p hp_eq).trans hplen

/-! ### Brick Wall Vertex Type and Graph Definition -/

/-- Vertices of the `(n₁, n₂, b₁, b₂)`-brick wall graph (`Brickwall_{n₁, n₂}^{b₁, b₂}`, Fig. 2
of arXiv:2402.02403):
* `black r c`: grid vertices on the `n₁ + 1` horizontal rows and `n₂ * (b₂ - 1) + 1` columns;
* `redEven ℓ j t`: the `b₁ - 2` interior red vertices on the `j`-th vertical wall (`0 ≤ j ≤ n₂`)
  of even layer `2 * ℓ` (`2 * ℓ < n₁`);
* `redOdd ℓ j t`: the `b₁ - 2` interior red vertices on the `j`-th vertical wall (`0 ≤ j < n₂`)
  of odd layer `2 * ℓ + 1` (`2 * ℓ + 1 < n₁`). -/
inductive BrickwallVertex (n₁ n₂ b₁ b₂ : ℕ) where
  | black (r : Fin (n₁ + 1)) (c : Fin (n₂ * (b₂ - 1) + 1))
  | redEven (ℓ : Fin ((n₁ + 1) / 2)) (j : Fin (n₂ + 1)) (t : Fin (b₁ - 2))
  | redOdd (ℓ : Fin (n₁ / 2)) (j : Fin n₂) (t : Fin (b₁ - 2))
  deriving DecidableEq

/-- Predicate identifying black (grid) vertices of the brick wall graph. -/
def BrickwallVertex.isBlack {n₁ n₂ b₁ b₂ : ℕ} : BrickwallVertex n₁ n₂ b₁ b₂ → Bool
  | .black _ _ => true
  | .redEven _ _ _ => false
  | .redOdd _ _ _ => false

@[simp]
theorem BrickwallVertex.isBlack_black {n₁ n₂ b₁ b₂ : ℕ}
    (r : Fin (n₁ + 1)) (c : Fin (n₂ * (b₂ - 1) + 1)) :
    (BrickwallVertex.black (b₁ := b₁) r c).isBlack = true := by rfl

@[simp]
theorem BrickwallVertex.isBlack_redEven {n₁ n₂ b₁ b₂ : ℕ}
    (ℓ : Fin ((n₁ + 1) / 2)) (j : Fin (n₂ + 1)) (t : Fin (b₁ - 2)) :
    (BrickwallVertex.redEven (n₁ := n₁) (n₂ := n₂) (b₁ := b₁) (b₂ := b₂) ℓ j t).isBlack = false :=
  by rfl

@[simp]
theorem BrickwallVertex.isBlack_redOdd {n₁ n₂ b₁ b₂ : ℕ}
    (ℓ : Fin (n₁ / 2)) (j : Fin n₂) (t : Fin (b₁ - 2)) :
    (BrickwallVertex.redOdd (n₁ := n₁) (n₂ := n₂) (b₁ := b₁) (b₂ := b₂) ℓ j t).isBlack = false :=
  by rfl

instance instFintypeBrickwallVertex (n₁ n₂ b₁ b₂ : ℕ) :
    Fintype (BrickwallVertex n₁ n₂ b₁ b₂) :=
  Fintype.ofEquiv _
    ({ toFun := fun
        | .black r c => Sum.inl (r, c)
        | .redEven ℓ j t => Sum.inr (Sum.inl (ℓ, j, t))
        | .redOdd ℓ j t => Sum.inr (Sum.inr (ℓ, j, t))
       invFun := fun
        | Sum.inl (r, c) => .black r c
        | Sum.inr (Sum.inl (ℓ, j, t)) => .redEven ℓ j t
        | Sum.inr (Sum.inr (ℓ, j, t)) => .redOdd ℓ j t
       left_inv := fun v ↦ by cases v <;> rfl
       right_inv := fun v ↦ by
        rcases v with ⟨_, _⟩ | (⟨_, _, _⟩ | ⟨_, _, _⟩) <;> rfl } :
      BrickwallVertex n₁ n₂ b₁ b₂ ≃
        (Fin (n₁ + 1) × Fin (n₂ * (b₂ - 1) + 1)) ⊕
        ((Fin ((n₁ + 1) / 2) × Fin (n₂ + 1) × Fin (b₁ - 2)) ⊕
         (Fin (n₁ / 2) × Fin n₂ × Fin (b₁ - 2)))).symm

/-- Directed edge relation generating `brickwallGraph n₁ n₂ b₁ b₂`. -/
private def brickwallRel (n₁ n₂ b₁ b₂ : ℕ) (u v : BrickwallVertex n₁ n₂ b₁ b₂) : Prop :=
  let h := (b₂ - 1) / 2
  (∃ r c₁ c₂, u = .black r c₁ ∧ v = .black r c₂ ∧ c₁.1 + 1 = c₂.1) ∨
  (b₁ = 2 ∧
    ((∃ (ℓ : Fin ((n₁ + 1) / 2)) (j : Fin (n₂ + 1)) (r₁ r₂ : Fin (n₁ + 1))
        (c : Fin (n₂ * (b₂ - 1) + 1)),
        r₁.1 = 2 * ℓ.1 ∧ r₂.1 = 2 * ℓ.1 + 1 ∧ c.1 = 2 * j.1 * h ∧
        u = .black r₁ c ∧ v = .black r₂ c) ∨
     (∃ (ℓ : Fin (n₁ / 2)) (j : Fin n₂) (r₁ r₂ : Fin (n₁ + 1))
        (c : Fin (n₂ * (b₂ - 1) + 1)),
        r₁.1 = 2 * ℓ.1 + 1 ∧ r₂.1 = 2 * ℓ.1 + 2 ∧ c.1 = (2 * j.1 + 1) * h ∧
        u = .black r₁ c ∧ v = .black r₂ c))) ∨
  (3 ≤ b₁ ∧
    ((∃ ℓ j r c t, r.1 = 2 * ℓ.1 ∧ c.1 = 2 * j.1 * h ∧ t.1 = 0 ∧
        u = .black r c ∧ v = .redEven ℓ j t) ∨
     (∃ ℓ j t₁ t₂, t₁.1 + 1 = t₂.1 ∧ u = .redEven ℓ j t₁ ∧ v = .redEven ℓ j t₂) ∨
     (∃ ℓ j r c t, r.1 = 2 * ℓ.1 + 1 ∧ c.1 = 2 * j.1 * h ∧ t.1 + 1 = b₁ - 2 ∧
        u = .redEven ℓ j t ∧ v = .black r c) ∨
     (∃ ℓ j r c t, r.1 = 2 * ℓ.1 + 1 ∧ c.1 = (2 * j.1 + 1) * h ∧ t.1 = 0 ∧
        u = .black r c ∧ v = .redOdd ℓ j t) ∨
     (∃ ℓ j t₁ t₂, t₁.1 + 1 = t₂.1 ∧ u = .redOdd ℓ j t₁ ∧ v = .redOdd ℓ j t₂) ∨
     (∃ ℓ j r c t, r.1 = 2 * ℓ.1 + 2 ∧ c.1 = (2 * j.1 + 1) * h ∧ t.1 + 1 = b₁ - 2 ∧
        u = .redOdd ℓ j t ∧ v = .black r c)))

/-- **The `(n₁, n₂, b₁, b₂)`-brick wall graph** (`Brickwall_{n₁, n₂}^{b₁, b₂}`, Section 4 and
Fig. 2 of arXiv:2402.02403). -/
def brickwallGraph (n₁ n₂ b₁ b₂ : ℕ) : SimpleGraph (BrickwallVertex n₁ n₂ b₁ b₂) :=
  SimpleGraph.fromRel (brickwallRel n₁ n₂ b₁ b₂)

/-- Horizontal adjacency along a row of `brickwallGraph`. -/
theorem brickwall_adj_horiz {n₁ n₂ b₁ b₂ : ℕ}
    (r : Fin (n₁ + 1)) (c₁ c₂ : Fin (n₂ * (b₂ - 1) + 1))
    (hc : c₁.1 + 1 = c₂.1 ∨ c₂.1 + 1 = c₁.1) :
    (brickwallGraph n₁ n₂ b₁ b₂).Adj (.black r c₁) (.black r c₂) := by
  refine ⟨by intro h; have := congrArg Fin.val (BrickwallVertex.black.inj h).2; omega, ?_⟩
  rcases hc with h | h
  · exact Or.inl (Or.inl ⟨r, c₁, c₂, rfl, rfl, h⟩)
  · exact Or.inr (Or.inl ⟨r, c₂, c₁, rfl, rfl, h⟩)

/-! ### Uniform C-Shaped Path Constructor Around Vertical Walls -/

/-- Vertices of a C-shaped path of `2 * ((b₂ - 1) / 2 + 1) + (b₁ - 2)` vertices around a vertical
wall `(rTop, cWall) — ... — (rBot, cWall)`, extending horizontally by `h = (b₂ - 1) / 2` in
direction `goRight` on both `rTop` and `rBot`. -/
@[expose] def cPathFun {n₁ n₂ b₁ b₂ : ℕ}
    (rTop rBot : Fin (n₁ + 1)) (cWall : ℕ) (goRight : Bool)
    (redOf : Fin (b₁ - 2) → BrickwallVertex n₁ n₂ b₁ b₂)
    (hcBound : ∀ d ≤ (b₂ - 1) / 2,
      (if goRight then cWall + d else cWall - d) < n₂ * (b₂ - 1) + 1) :
    Fin (2 * ((b₂ - 1) / 2 + 1) + (b₁ - 2)) → BrickwallVertex n₁ n₂ b₁ b₂ :=
  let h := (b₂ - 1) / 2
  fun i ↦
    if h1 : i.1 ≤ h then
      .black rTop ⟨if goRight then cWall + (h - i.1) else cWall - (h - i.1),
        hcBound (h - i.1) (by omega)⟩
    else if h2 : i.1 < h + 1 + (b₁ - 2) then
      redOf ⟨i.1 - (h + 1), by omega⟩
    else
      let d := i.1 - (h + 1 + (b₁ - 2))
      .black rBot ⟨if goRight then cWall + d else cWall - d, hcBound d (by omega)⟩

/-- Evaluation of `cPathFun` on the top horizontal arm (`i ≤ (b₂ - 1) / 2`). -/
theorem cPathFun_of_le {n₁ n₂ b₁ b₂ : ℕ}
    {rTop rBot : Fin (n₁ + 1)} {cWall : ℕ} {goRight : Bool}
    {redOf : Fin (b₁ - 2) → BrickwallVertex n₁ n₂ b₁ b₂}
    {hcBound : ∀ d ≤ (b₂ - 1) / 2,
      (if goRight then cWall + d else cWall - d) < n₂ * (b₂ - 1) + 1}
    {i : Fin (2 * ((b₂ - 1) / 2 + 1) + (b₁ - 2))} (h1 : i.1 ≤ (b₂ - 1) / 2) :
    cPathFun rTop rBot cWall goRight redOf hcBound i =
      .black rTop ⟨if goRight then cWall + ((b₂ - 1) / 2 - i.1) else cWall - ((b₂ - 1) / 2 - i.1),
        hcBound ((b₂ - 1) / 2 - i.1) (by omega)⟩ := by
  simp only [cPathFun, h1, dite_true]

/-- Evaluation of `cPathFun` on the middle vertical red segment. -/
theorem cPathFun_of_mid {n₁ n₂ b₁ b₂ : ℕ}
    {rTop rBot : Fin (n₁ + 1)} {cWall : ℕ} {goRight : Bool}
    {redOf : Fin (b₁ - 2) → BrickwallVertex n₁ n₂ b₁ b₂}
    {hcBound : ∀ d ≤ (b₂ - 1) / 2,
      (if goRight then cWall + d else cWall - d) < n₂ * (b₂ - 1) + 1}
    {i : Fin (2 * ((b₂ - 1) / 2 + 1) + (b₁ - 2))}
    (h1 : ¬ i.1 ≤ (b₂ - 1) / 2) (h2 : i.1 < (b₂ - 1) / 2 + 1 + (b₁ - 2)) :
    cPathFun rTop rBot cWall goRight redOf hcBound i =
      redOf ⟨i.1 - ((b₂ - 1) / 2 + 1), by omega⟩ := by
  simp only [cPathFun, h1, h2, dite_false, dite_true]

/-- Evaluation of `cPathFun` on the bottom horizontal arm. -/
theorem cPathFun_of_ge {n₁ n₂ b₁ b₂ : ℕ}
    {rTop rBot : Fin (n₁ + 1)} {cWall : ℕ} {goRight : Bool}
    {redOf : Fin (b₁ - 2) → BrickwallVertex n₁ n₂ b₁ b₂}
    {hcBound : ∀ d ≤ (b₂ - 1) / 2,
      (if goRight then cWall + d else cWall - d) < n₂ * (b₂ - 1) + 1}
    {i : Fin (2 * ((b₂ - 1) / 2 + 1) + (b₁ - 2))}
    (h1 : ¬ i.1 ≤ (b₂ - 1) / 2) (h2 : ¬ i.1 < (b₂ - 1) / 2 + 1 + (b₁ - 2)) :
    cPathFun rTop rBot cWall goRight redOf hcBound i =
      let d := i.1 - ((b₂ - 1) / 2 + 1 + (b₁ - 2))
      .black rBot ⟨if goRight then cWall + d else cWall - d, hcBound d (by omega)⟩ := by
  simp only [cPathFun, h1, h2, dite_false]

private def cPath_mk {n₁ n₂ b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁)
    (rTop rBot : Fin (n₁ + 1)) (hrne : rTop ≠ rBot)
    (cWall : ℕ) (goRight : Bool)
    (hsub : goRight = false → (b₂ - 1) / 2 ≤ cWall)
    (redOf : Fin (b₁ - 2) → BrickwallVertex n₁ n₂ b₁ b₂)
    (hred_inj : Function.Injective redOf)
    (hred_not_black : ∀ t, (redOf t).isBlack = false)
    (hcBound : ∀ d ≤ (b₂ - 1) / 2,
      (if goRight then cWall + d else cWall - d) < n₂ * (b₂ - 1) + 1)
    (hwall2 : b₁ = 2 →
      (brickwallGraph n₁ n₂ b₁ b₂).Adj
        (.black rTop ⟨cWall, by simpa using hcBound 0 (Nat.zero_le _)⟩)
        (.black rBot ⟨cWall, by simpa using hcBound 0 (Nat.zero_le _)⟩))
    (htop3 : ∀ (h3 : 3 ≤ b₁),
      (brickwallGraph n₁ n₂ b₁ b₂).Adj
        (.black rTop ⟨cWall, by simpa using hcBound 0 (Nat.zero_le _)⟩)
        (redOf ⟨0, by omega⟩))
    (hmid3 : ∀ (t₁ t₂ : Fin (b₁ - 2)), t₁.1 + 1 = t₂.1 →
      (brickwallGraph n₁ n₂ b₁ b₂).Adj (redOf t₁) (redOf t₂))
    (hbot3 : ∀ (h3 : 3 ≤ b₁),
      (brickwallGraph n₁ n₂ b₁ b₂).Adj
        (redOf ⟨b₁ - 3, by omega⟩)
        (.black rBot ⟨cWall, by simpa using hcBound 0 (Nat.zero_le _)⟩)) :
    {φ : pathGraph (2 * ((b₂ - 1) / 2 + 1) + (b₁ - 2)) →g brickwallGraph n₁ n₂ b₁ b₂ //
      Function.Injective φ ∧ ∀ i, φ i = cPathFun rTop rBot cWall goRight redOf hcBound i} := by
  let h := (b₂ - 1) / 2
  let f := cPathFun rTop rBot cWall goRight redOf hcBound
  have hadj_succ : ∀ (i : ℕ) (hi : i + 1 < 2 * (h + 1) + (b₁ - 2)),
      (brickwallGraph n₁ n₂ b₁ b₂).Adj (f ⟨i, by omega⟩) (f ⟨i + 1, hi⟩) := by
    intro i hi
    by_cases h1 : i + 1 ≤ h
    · -- Both in top arm
      have h1' : i ≤ (b₂ - 1) / 2 := by omega
      have h1'' : i + 1 ≤ (b₂ - 1) / 2 := h1
      simp only [f, cPathFun, h1', h1'', dite_true]
      apply brickwall_adj_horiz
      cases goRight
      · left; dsimp; have := hsub rfl; omega
      · right; dsimp; omega
    · by_cases h2 : i = h
      · -- Transition from top corner `i = h` to `i + 1 = h + 1`
        subst h2
        have htop_eq : f ⟨h, by omega⟩ =
            .black rTop ⟨cWall, by simpa using hcBound 0 (Nat.zero_le _)⟩ := by
          have hle : h ≤ (b₂ - 1) / 2 := le_refl _
          simp only [f, cPathFun, hle, dite_true, h, Nat.sub_self]
          cases goRight <;> simp
        rw [htop_eq]
        by_cases hb12 : b₁ = 2
        · have hbot_eq : f ⟨h + 1, hi⟩ =
              .black rBot ⟨cWall, by simpa using hcBound 0 (Nat.zero_le _)⟩ := by
            have hn1 : ¬ (h + 1 ≤ (b₂ - 1) / 2) := by omega
            have hn2 : ¬ (h + 1 < (b₂ - 1) / 2 + 1 + (b₁ - 2)) := by omega
            simp only [f, cPathFun, hn1, hn2, dite_false]
            cases goRight <;> (congr 1; ext; dsimp [h]; omega)
          rw [hbot_eq]
          exact hwall2 hb12
        · have h3 : 3 ≤ b₁ := by omega
          have hred_eq : f ⟨h + 1, hi⟩ = redOf ⟨0, by omega⟩ := by
            have hn1 : ¬ (h + 1 ≤ (b₂ - 1) / 2) := by omega
            have hy2 : h + 1 < (b₂ - 1) / 2 + 1 + (b₁ - 2) := by omega
            simp only [f, cPathFun, hn1, dite_false, hy2, dite_true]
            congr 1; ext; dsimp [h]; omega
          rw [hred_eq]
          exact htop3 h3
      · by_cases h3 : i + 1 < h + 1 + (b₁ - 2)
        · -- Both in middle red segment
          have hn1a : ¬ (i ≤ (b₂ - 1) / 2) := by omega
          have hn1b : ¬ (i + 1 ≤ (b₂ - 1) / 2) := by omega
          have hy2a : i < (b₂ - 1) / 2 + 1 + (b₁ - 2) := by omega
          have hy2b : i + 1 < (b₂ - 1) / 2 + 1 + (b₁ - 2) := h3
          simp only [f, cPathFun, hn1a, hn1b, dite_false, hy2a, hy2b, dite_true]
          exact hmid3 ⟨i - (h + 1), by omega⟩ ⟨i + 1 - (h + 1), by omega⟩ (by dsimp; omega)
        · by_cases h4 : i < h + 1 + (b₁ - 2)
          · -- Transition from last red vertex to bottom corner `(rBot, cWall)`
            have h3b : 3 ≤ b₁ := by omega
            have hred_eq : f ⟨i, by omega⟩ = redOf ⟨b₁ - 3, by omega⟩ := by
              have hn1 : ¬ (i ≤ (b₂ - 1) / 2) := by omega
              have hy2 : i < (b₂ - 1) / 2 + 1 + (b₁ - 2) := h4
              simp only [f, cPathFun, hn1, dite_false, hy2, dite_true]
              congr 1; ext; dsimp [h]; omega
            have hbot_eq : f ⟨i + 1, hi⟩ =
                .black rBot ⟨cWall, by simpa using hcBound 0 (Nat.zero_le _)⟩ := by
              have hn1 : ¬ (i + 1 ≤ (b₂ - 1) / 2) := by omega
              have hn2 : ¬ (i + 1 < (b₂ - 1) / 2 + 1 + (b₁ - 2)) := h3
              simp only [f, cPathFun, hn1, hn2, dite_false]
              cases goRight <;> (congr 1; ext; dsimp [h]; omega)
            rw [hred_eq, hbot_eq]
            exact hbot3 h3b
          · -- Both in bottom arm
            have hn1a : ¬ (i ≤ (b₂ - 1) / 2) := by omega
            have hn1b : ¬ (i + 1 ≤ (b₂ - 1) / 2) := by omega
            have hn2a : ¬ (i < (b₂ - 1) / 2 + 1 + (b₁ - 2)) := h4
            have hn2b : ¬ (i + 1 < (b₂ - 1) / 2 + 1 + (b₁ - 2)) := h3
            simp only [f, cPathFun, hn1a, hn1b, hn2a, hn2b, dite_false]
            apply brickwall_adj_horiz
            cases goRight
            · right; dsimp; have := hsub rfl; omega
            · left; dsimp; omega
  have hinj : Function.Injective f := by
    intro a b hab
    simp only [f, cPathFun] at hab
    by_cases ha1 : a.1 ≤ (b₂ - 1) / 2 <;> by_cases hb1 : b.1 ≤ (b₂ - 1) / 2
    · simp only [ha1, hb1, dite_true] at hab
      have hc := congrArg Fin.val (BrickwallVertex.black.inj hab).2
      cases goRight
      · dsimp at hc; have := hsub rfl; exact Fin.ext (by omega)
      · dsimp at hc; exact Fin.ext (by omega)
    · simp only [ha1, dite_true, hb1, dite_false] at hab
      by_cases hb2 : b.1 < (b₂ - 1) / 2 + 1 + (b₁ - 2)
      · simp only [hb2, dite_true] at hab
        have hbl := congrArg BrickwallVertex.isBlack hab
        simp [hred_not_black] at hbl
      · simp only [hb2, dite_false] at hab
        exact absurd (BrickwallVertex.black.inj hab).1 hrne
    · simp only [ha1, dite_false, hb1, dite_true] at hab
      by_cases ha2 : a.1 < (b₂ - 1) / 2 + 1 + (b₁ - 2)
      · simp only [ha2, dite_true] at hab
        have hbl := congrArg BrickwallVertex.isBlack hab
        simp [hred_not_black] at hbl
      · simp only [ha2, dite_false] at hab
        exact absurd (BrickwallVertex.black.inj hab).1.symm hrne
    · simp only [ha1, hb1, dite_false] at hab
      by_cases ha2 : a.1 < (b₂ - 1) / 2 + 1 + (b₁ - 2) <;>
        by_cases hb2 : b.1 < (b₂ - 1) / 2 + 1 + (b₁ - 2)
      · simp only [ha2, hb2, dite_true] at hab
        have hEq := congrArg Fin.val (hred_inj hab)
        dsimp at hEq
        exact Fin.ext (by omega)
      · simp only [ha2, dite_true, hb2, dite_false] at hab
        have hbl := congrArg BrickwallVertex.isBlack hab
        simp [hred_not_black] at hbl
      · simp only [ha2, dite_false, hb2, dite_true] at hab
        have hbl := congrArg BrickwallVertex.isBlack hab
        simp [hred_not_black] at hbl
      · simp only [ha2, hb2, dite_false] at hab
        have hc := congrArg Fin.val (BrickwallVertex.black.inj hab).2
        cases goRight
        · dsimp at hc; have := hsub rfl; exact Fin.ext (by omega)
        · dsimp at hc; exact Fin.ext (by omega)
  refine ⟨⟨f, ?_⟩, hinj, fun _ ↦ rfl⟩
  intro a b hab
  rw [SimpleGraph.pathGraph_adj] at hab
  rcases hab with hlt | hgt
  · have h1 : b = ⟨a.1 + 1, by omega⟩ := Fin.ext hlt.symm
    rw [h1]
    exact hadj_succ a.1 (by omega)
  · have h1 : a = ⟨b.1 + 1, by omega⟩ := Fin.ext hgt.symm
    rw [h1]
    exact (hadj_succ b.1 (by omega)).symm

/-- Build the four C-path families (`evenRight`, `evenLeft`, `oddLeft`, `oddRight`), each of
`b₁ + b₂ - 1` vertices (`2 * (h + 1) + (b₁ - 2)`). -/
def evenRightPath {n₁ n₂ b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 3 ≤ b₂) (hodd : Odd b₂)
    (ℓ : Fin ((n₁ + 1) / 2)) (j : Fin n₂) :
    {φ : pathGraph (2 * ((b₂ - 1) / 2 + 1) + (b₁ - 2)) →g brickwallGraph n₁ n₂ b₁ b₂ //
      Function.Injective φ ∧
      ∀ i, φ i = cPathFun ⟨2 * ℓ.1, by omega⟩ ⟨2 * ℓ.1 + 1, by omega⟩
        (2 * j.1 * ((b₂ - 1) / 2)) true
        (fun t ↦ .redEven ℓ ⟨j.1, by omega⟩ t)
        (fun d hd ↦ by
          rcases hodd with ⟨k, rfl⟩
          have hk : (2 * k + 1 - 1) / 2 = k := by omega
          rw [hk] at hd ⊢; dsimp; nlinarith [j.2]) i} := by
  refine cPath_mk hb₁ ⟨2 * ℓ.1, by omega⟩ ⟨2 * ℓ.1 + 1, by omega⟩
    (by simp [Fin.ext_iff]) (2 * j.1 * ((b₂ - 1) / 2)) true (fun h ↦ by cases h)
    (fun t ↦ .redEven ℓ ⟨j.1, by omega⟩ t)
    (fun t₁ t₂ h ↦ by cases h; rfl) (fun _ ↦ rfl)
    (fun d hd ↦ by
      rcases hodd with ⟨k, rfl⟩
      have hk : (2 * k + 1 - 1) / 2 = k := by omega
      rw [hk] at hd ⊢; dsimp; nlinarith [j.2])
    ?_ ?_ ?_ ?_
  · intro hb12
    refine ⟨(by
      intro h; have := congrArg Fin.val (BrickwallVertex.black.inj h).1; simp at this), ?_⟩
    exact Or.inl (Or.inr (Or.inl
      ⟨hb12, Or.inl ⟨ℓ, ⟨j.1, by omega⟩, _, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩))
  · intro h3
    refine ⟨(by intro h; cases h), ?_⟩
    exact Or.inl (Or.inr (Or.inr
      ⟨h3, Or.inl ⟨ℓ, ⟨j.1, by omega⟩, _, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩))
  · intro t₁ t₂ ht
    have h3 : 3 ≤ b₁ := by omega
    refine ⟨(by intro h; cases h; omega), ?_⟩
    exact Or.inl (Or.inr (Or.inr
      ⟨h3, Or.inr (Or.inl ⟨ℓ, ⟨j.1, by omega⟩, t₁, t₂, ht, rfl, rfl⟩)⟩))
  · intro h3
    refine ⟨(by intro h; cases h), ?_⟩
    exact Or.inl (Or.inr (Or.inr ⟨h3, Or.inr (Or.inr (Or.inl
      ⟨ℓ, ⟨j.1, by omega⟩, _, _, _, rfl, rfl, by dsimp; omega, rfl, rfl⟩))⟩))

/-- Even-layer left-going C-path family around wall `j + 1`. -/
def evenLeftPath {n₁ n₂ b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 3 ≤ b₂) (hodd : Odd b₂)
    (ℓ : Fin ((n₁ + 1) / 2)) (j : Fin n₂) :
    {φ : pathGraph (2 * ((b₂ - 1) / 2 + 1) + (b₁ - 2)) →g brickwallGraph n₁ n₂ b₁ b₂ //
      Function.Injective φ ∧
      ∀ i, φ i = cPathFun ⟨2 * ℓ.1, by omega⟩ ⟨2 * ℓ.1 + 1, by omega⟩
        (2 * (j.1 + 1) * ((b₂ - 1) / 2)) false
        (fun t ↦ .redEven ℓ ⟨j.1 + 1, by omega⟩ t)
        (fun d hd ↦ by
          rcases hodd with ⟨k, rfl⟩
          have hk : (2 * k + 1 - 1) / 2 = k := by omega
          rw [hk] at hd ⊢; dsimp
          exact lt_of_le_of_lt (Nat.sub_le _ _) (by nlinarith [j.2])) i} := by
  refine cPath_mk hb₁ ⟨2 * ℓ.1, by omega⟩ ⟨2 * ℓ.1 + 1, by omega⟩
    (by simp [Fin.ext_iff]) (2 * (j.1 + 1) * ((b₂ - 1) / 2)) false
    (fun _ ↦ Nat.le_mul_of_pos_left _ (by omega))
    (fun t ↦ .redEven ℓ ⟨j.1 + 1, by omega⟩ t)
    (fun t₁ t₂ h ↦ by cases h; rfl) (fun _ ↦ rfl)
    (fun d hd ↦ by
      rcases hodd with ⟨k, rfl⟩
      have hk : (2 * k + 1 - 1) / 2 = k := by omega
      rw [hk] at hd ⊢; dsimp
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by nlinarith [j.2]))
    ?_ ?_ ?_ ?_
  · intro hb12
    refine ⟨(by
      intro h; have := congrArg Fin.val (BrickwallVertex.black.inj h).1; simp at this), ?_⟩
    exact Or.inl (Or.inr (Or.inl
      ⟨hb12, Or.inl ⟨ℓ, ⟨j.1 + 1, by omega⟩, _, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩))
  · intro h3
    refine ⟨(by intro h; cases h), ?_⟩
    exact Or.inl (Or.inr (Or.inr
      ⟨h3, Or.inl ⟨ℓ, ⟨j.1 + 1, by omega⟩, _, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩))
  · intro t₁ t₂ ht
    have h3 : 3 ≤ b₁ := by omega
    refine ⟨(by intro h; cases h; omega), ?_⟩
    exact Or.inl (Or.inr (Or.inr
      ⟨h3, Or.inr (Or.inl ⟨ℓ, ⟨j.1 + 1, by omega⟩, t₁, t₂, ht, rfl, rfl⟩)⟩))
  · intro h3
    refine ⟨(by intro h; cases h), ?_⟩
    exact Or.inl (Or.inr (Or.inr ⟨h3, Or.inr (Or.inr (Or.inl
      ⟨ℓ, ⟨j.1 + 1, by omega⟩, _, _, _, rfl, rfl, by dsimp; omega, rfl, rfl⟩))⟩))

/-- Odd-layer left-going C-path family around wall `j`. -/
def oddLeftPath {n₁ n₂ b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 3 ≤ b₂) (hodd : Odd b₂)
    (ℓ : Fin (n₁ / 2)) (j : Fin n₂) :
    {φ : pathGraph (2 * ((b₂ - 1) / 2 + 1) + (b₁ - 2)) →g brickwallGraph n₁ n₂ b₁ b₂ //
      Function.Injective φ ∧
      ∀ i, φ i = cPathFun ⟨2 * ℓ.1 + 1, by omega⟩ ⟨2 * ℓ.1 + 2, by omega⟩
        ((2 * j.1 + 1) * ((b₂ - 1) / 2)) false
        (fun t ↦ .redOdd ℓ j t)
        (fun d hd ↦ by
          rcases hodd with ⟨k, rfl⟩
          have hk : (2 * k + 1 - 1) / 2 = k := by omega
          rw [hk] at hd ⊢; dsimp
          exact lt_of_le_of_lt (Nat.sub_le _ _) (by nlinarith [j.2])) i} := by
  refine cPath_mk hb₁ ⟨2 * ℓ.1 + 1, by omega⟩ ⟨2 * ℓ.1 + 2, by omega⟩
    (by simp [Fin.ext_iff]) ((2 * j.1 + 1) * ((b₂ - 1) / 2)) false
    (fun _ ↦ Nat.le_mul_of_pos_left _ (by omega))
    (fun t ↦ .redOdd ℓ j t)
    (fun t₁ t₂ h ↦ by cases h; rfl) (fun _ ↦ rfl)
    (fun d hd ↦ by
      rcases hodd with ⟨k, rfl⟩
      have hk : (2 * k + 1 - 1) / 2 = k := by omega
      rw [hk] at hd ⊢; dsimp
      exact lt_of_le_of_lt (Nat.sub_le _ _) (by nlinarith [j.2]))
    ?_ ?_ ?_ ?_
  · intro hb12
    refine ⟨(by
      intro h; have := congrArg Fin.val (BrickwallVertex.black.inj h).1; simp at this), ?_⟩
    exact Or.inl (Or.inr (Or.inl ⟨hb12, Or.inr ⟨ℓ, j, _, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩))
  · intro h3
    refine ⟨(by intro h; cases h), ?_⟩
    exact Or.inl (Or.inr (Or.inr ⟨h3, Or.inr (Or.inr (Or.inr (Or.inl
      ⟨ℓ, j, _, _, _, rfl, rfl, rfl, rfl, rfl⟩)))⟩))
  · intro t₁ t₂ ht
    have h3 : 3 ≤ b₁ := by omega
    refine ⟨(by intro h; cases h; omega), ?_⟩
    exact Or.inl (Or.inr (Or.inr ⟨h3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨ℓ, j, t₁, t₂, ht, rfl, rfl⟩))))⟩))
  · intro h3
    refine ⟨(by intro h; cases h), ?_⟩
    exact Or.inl (Or.inr (Or.inr ⟨h3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨ℓ, j, _, _, _, rfl, rfl, by dsimp; omega, rfl, rfl⟩))))⟩))

/-- Odd-layer right-going C-path family around wall `j`. -/
def oddRightPath {n₁ n₂ b₁ b₂ : ℕ} (hb₁ : 2 ≤ b₁) (hb₂ : 3 ≤ b₂) (hodd : Odd b₂)
    (ℓ : Fin (n₁ / 2)) (j : Fin n₂) :
    {φ : pathGraph (2 * ((b₂ - 1) / 2 + 1) + (b₁ - 2)) →g brickwallGraph n₁ n₂ b₁ b₂ //
      Function.Injective φ ∧
      ∀ i, φ i = cPathFun ⟨2 * ℓ.1 + 1, by omega⟩ ⟨2 * ℓ.1 + 2, by omega⟩
        ((2 * j.1 + 1) * ((b₂ - 1) / 2)) true
        (fun t ↦ .redOdd ℓ j t)
        (fun d hd ↦ by
          rcases hodd with ⟨k, rfl⟩
          have hk : (2 * k + 1 - 1) / 2 = k := by omega
          rw [hk] at hd ⊢; dsimp; nlinarith [j.2]) i} := by
  refine cPath_mk hb₁ ⟨2 * ℓ.1 + 1, by omega⟩ ⟨2 * ℓ.1 + 2, by omega⟩
    (by simp [Fin.ext_iff]) ((2 * j.1 + 1) * ((b₂ - 1) / 2)) true (fun h ↦ by cases h)
    (fun t ↦ .redOdd ℓ j t)
    (fun t₁ t₂ h ↦ by cases h; rfl) (fun _ ↦ rfl)
    (fun d hd ↦ by
      rcases hodd with ⟨k, rfl⟩
      have hk : (2 * k + 1 - 1) / 2 = k := by omega
      rw [hk] at hd ⊢; dsimp; nlinarith [j.2])
    ?_ ?_ ?_ ?_
  · intro hb12
    refine ⟨(by
      intro h; have := congrArg Fin.val (BrickwallVertex.black.inj h).1; simp at this), ?_⟩
    exact Or.inl (Or.inr (Or.inl ⟨hb12, Or.inr ⟨ℓ, j, _, _, _, rfl, rfl, rfl, rfl, rfl⟩⟩))
  · intro h3
    refine ⟨(by intro h; cases h), ?_⟩
    exact Or.inl (Or.inr (Or.inr ⟨h3, Or.inr (Or.inr (Or.inr (Or.inl
      ⟨ℓ, j, _, _, _, rfl, rfl, rfl, rfl, rfl⟩)))⟩))
  · intro t₁ t₂ ht
    have h3 : 3 ≤ b₁ := by omega
    refine ⟨(by intro h; cases h; omega), ?_⟩
    exact Or.inl (Or.inr (Or.inr ⟨h3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨ℓ, j, t₁, t₂, ht, rfl, rfl⟩))))⟩))
  · intro h3
    refine ⟨(by intro h; cases h), ?_⟩
    exact Or.inl (Or.inr (Or.inr ⟨h3, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨ℓ, j, _, _, _, rfl, rfl, by dsimp; omega, rfl, rfl⟩))))⟩))

/-! ### Connectivity of `brickwallGraph` -/

/-- `brickwallGraph n₁ n₂ b₁ b₂` is connected for all valid parameters
`1 ≤ n₁, 1 ≤ n₂, 2 ≤ b₁, 3 ≤ b₂, Odd b₂`. -/
theorem brickwallGraph_connected {n₁ n₂ b₁ b₂ : ℕ}
    (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂) (hb₁ : 2 ≤ b₁) (hb₂ : 3 ≤ b₂) (hodd : Odd b₂) :
    (brickwallGraph n₁ n₂ b₁ b₂).Connected := by
  have : Nonempty (BrickwallVertex n₁ n₂ b₁ b₂) :=
    ⟨.black ⟨0, by omega⟩ ⟨0, by omega⟩⟩
  refine SimpleGraph.Connected.mk fun u v ↦ ?_
  -- Every vertex reaches `black 0 0`
  have hrow_reach : ∀ (r : Fin (n₁ + 1)) (c : Fin (n₂ * (b₂ - 1) + 1)),
      (brickwallGraph n₁ n₂ b₁ b₂).Reachable (.black r ⟨0, by omega⟩) (.black r c) := by
    intro r c
    rcases c with ⟨k, hk⟩
    induction k with
    | zero => exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      exact (ih (by omega)).trans
        (brickwall_adj_horiz r ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Or.inl rfl)).reachable
  have hpath_reach : ∀ {M : ℕ} (hM : 1 ≤ M) (φ : pathGraph M →g brickwallGraph n₁ n₂ b₁ b₂)
      (a b : Fin M), (brickwallGraph n₁ n₂ b₁ b₂).Reachable (φ a) (φ b) := by
    intro M hM φ a b
    exact ((pathGraph_connected (n := M) hM).preconnected a b).map φ
  have hstep_row : ∀ (r : ℕ) (hr : r < n₁),
      (brickwallGraph n₁ n₂ b₁ b₂).Reachable
        (.black ⟨r, by omega⟩ ⟨0, by omega⟩) (.black ⟨r + 1, by omega⟩ ⟨0, by omega⟩) := by
    intro r hr
    by_cases hev : r % 2 = 0
    · let ℓ : Fin ((n₁ + 1) / 2) := ⟨r / 2, by omega⟩
      let P := evenRightPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ ⟨0, by omega⟩
      have htop : P.1 ⟨(b₂ - 1) / 2, by omega⟩ = .black ⟨r, by omega⟩ ⟨0, by omega⟩ := by
        rw [P.2.2]; simp only [cPathFun, le_refl, dite_true, Nat.sub_self]; congr 1 <;>
          (ext; dsimp [ℓ]; omega)
      have hbot : P.1 ⟨(b₂ - 1) / 2 + 1 + (b₁ - 2), by omega⟩ =
          .black ⟨r + 1, by omega⟩ ⟨0, by omega⟩ := by
        rw [P.2.2]
        have hn1 : ¬ ((b₂ - 1) / 2 + 1 + (b₁ - 2) ≤ (b₂ - 1) / 2) := by omega
        have hn2 : ¬ ((b₂ - 1) / 2 + 1 + (b₁ - 2) < (b₂ - 1) / 2 + 1 + (b₁ - 2)) := by omega
        simp only [cPathFun, hn1, hn2, dite_false]
        congr 1 <;> (ext; dsimp [ℓ]; omega)
      have h0 := hpath_reach (by omega) P.1 ⟨(b₂ - 1) / 2, by omega⟩
        ⟨(b₂ - 1) / 2 + 1 + (b₁ - 2), by omega⟩
      simpa [htop, hbot] using h0
    · let ℓ : Fin (n₁ / 2) := ⟨(r - 1) / 2, by omega⟩
      let P := oddLeftPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ ⟨0, by omega⟩
      have htop : P.1 ⟨0, by omega⟩ = .black ⟨r, by omega⟩ ⟨0, by omega⟩ := by
        rw [P.2.2]; simp only [cPathFun, Nat.zero_le, dite_true]; congr 1 <;>
          (ext; dsimp [ℓ]; omega)
      have hbot : P.1 ⟨2 * ((b₂ - 1) / 2) + 1 + (b₁ - 2), by omega⟩ =
          .black ⟨r + 1, by omega⟩ ⟨0, by omega⟩ := by
        rw [P.2.2]
        have hn1 : ¬ (2 * ((b₂ - 1) / 2) + 1 + (b₁ - 2) ≤ (b₂ - 1) / 2) := by omega
        have hn2 : ¬ (2 * ((b₂ - 1) / 2) + 1 + (b₁ - 2) < (b₂ - 1) / 2 + 1 + (b₁ - 2)) := by
          rcases hodd with ⟨k, rfl⟩; omega
        simp only [cPathFun, hn1, hn2, dite_false]
        congr 1 <;> (ext; dsimp [ℓ]; omega)
      have h0 := hpath_reach (by omega) P.1 ⟨0, by omega⟩
        ⟨2 * ((b₂ - 1) / 2) + 1 + (b₁ - 2), by omega⟩
      rw [htop, hbot] at h0
      exact h0
  have hblack_reach : ∀ r c,
      (brickwallGraph n₁ n₂ b₁ b₂).Reachable (.black ⟨0, by omega⟩ ⟨0, by omega⟩) (.black r c) := by
    intro r c
    have hr0 : ∀ k (hk : k ≤ n₁),
        (brickwallGraph n₁ n₂ b₁ b₂).Reachable
          (.black ⟨0, by omega⟩ ⟨0, by omega⟩) (.black ⟨k, by omega⟩ ⟨0, by omega⟩) := by
      intro k
      induction k with
      | zero => intro _; exact SimpleGraph.Reachable.refl _
      | succ k ih => intro hk; exact (ih (by omega)).trans (hstep_row k (by omega))
    exact (hr0 r.1 (by omega)).trans (hrow_reach r c)
  have hreach_all : ∀ x : BrickwallVertex n₁ n₂ b₁ b₂,
      (brickwallGraph n₁ n₂ b₁ b₂).Reachable (.black ⟨0, by omega⟩ ⟨0, by omega⟩) x := by
    intro x
    cases x with
    | black r c => exact hblack_reach r c
    | redEven ℓ j t =>
      by_cases hj : j.1 < n₂
      · let P := evenRightPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ ⟨j.1, hj⟩
        have hbl : P.1 ⟨(b₂ - 1) / 2, by omega⟩ = .black ⟨2 * ℓ.1, by omega⟩
            ⟨2 * j.1 * ((b₂ - 1) / 2), by
              rcases hodd with ⟨k, rfl⟩
              have hk : (2 * k + 1 - 1) / 2 = k := by omega
              have hk2 : 2 * k + 1 - 1 = 2 * k := by omega
              rw [hk, hk2]; nlinarith [j.2]⟩ := by
          rw [P.2.2]; simp only [cPathFun, le_refl, dite_true, Nat.sub_self]
          congr 1
        have hrd : P.1 ⟨(b₂ - 1) / 2 + 1 + t.1, by omega⟩ = .redEven ℓ j t := by
          rw [P.2.2]
          have hn1 : ¬ ((b₂ - 1) / 2 + 1 + t.1 ≤ (b₂ - 1) / 2) := by omega
          have hy2 : (b₂ - 1) / 2 + 1 + t.1 < (b₂ - 1) / 2 + 1 + (b₁ - 2) := by omega
          simp only [cPathFun, hn1, dite_false, hy2, dite_true]
          congr 1; ext; dsimp; omega
        have hp := hpath_reach (by omega) P.1 ⟨(b₂ - 1) / 2, by omega⟩
          ⟨(b₂ - 1) / 2 + 1 + t.1, by omega⟩
        rw [hbl, hrd] at hp
        exact (hblack_reach _ _).trans hp
      · have hj_eq : j.1 = n₂ := by omega
        let P := evenLeftPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ ⟨n₂ - 1, by omega⟩
        have hbl : P.1 ⟨(b₂ - 1) / 2, by omega⟩ = .black ⟨2 * ℓ.1, by omega⟩
            ⟨2 * n₂ * ((b₂ - 1) / 2), by
              rcases hodd with ⟨k, rfl⟩
              have hk : (2 * k + 1 - 1) / 2 = k := by omega
              have hk2 : 2 * k + 1 - 1 = 2 * k := by omega
              rw [hk, hk2]; nlinarith⟩ := by
          rw [P.2.2]; simp only [cPathFun, le_refl, dite_true, Nat.sub_self]
          congr 1; ext; dsimp; rw [Nat.sub_add_cancel hn₂]
        have hrd : P.1 ⟨(b₂ - 1) / 2 + 1 + t.1, by omega⟩ = .redEven ℓ j t := by
          rw [P.2.2]
          have hn1 : ¬ ((b₂ - 1) / 2 + 1 + t.1 ≤ (b₂ - 1) / 2) := by omega
          have hy2 : (b₂ - 1) / 2 + 1 + t.1 < (b₂ - 1) / 2 + 1 + (b₁ - 2) := by omega
          simp only [cPathFun, hn1, dite_false, hy2, dite_true]
          congr 1 <;> (ext; dsimp; omega)
        have hp := hpath_reach (by omega) P.1 ⟨(b₂ - 1) / 2, by omega⟩
          ⟨(b₂ - 1) / 2 + 1 + t.1, by omega⟩
        rw [hbl, hrd] at hp
        exact (hblack_reach _ _).trans hp
    | redOdd ℓ j t =>
      let P := oddLeftPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ℓ j
      have hbl : P.1 ⟨(b₂ - 1) / 2, by omega⟩ = .black ⟨2 * ℓ.1 + 1, by omega⟩
          ⟨(2 * j.1 + 1) * ((b₂ - 1) / 2), by
            rcases hodd with ⟨k, rfl⟩
            have hk : (2 * k + 1 - 1) / 2 = k := by omega
            have hk2 : 2 * k + 1 - 1 = 2 * k := by omega
            rw [hk, hk2]; nlinarith [j.2]⟩ := by
        rw [P.2.2]; simp only [cPathFun, le_refl, dite_true, Nat.sub_self]
        congr 1
      have hrd : P.1 ⟨(b₂ - 1) / 2 + 1 + t.1, by omega⟩ = .redOdd ℓ j t := by
        rw [P.2.2]
        have hn1 : ¬ ((b₂ - 1) / 2 + 1 + t.1 ≤ (b₂ - 1) / 2) := by omega
        have hy2 : (b₂ - 1) / 2 + 1 + t.1 < (b₂ - 1) / 2 + 1 + (b₁ - 2) := by omega
        simp only [cPathFun, hn1, dite_false, hy2, dite_true]
        congr 1; ext; dsimp; omega
      have hp := hpath_reach (by omega) P.1 ⟨(b₂ - 1) / 2, by omega⟩
        ⟨(b₂ - 1) / 2 + 1 + t.1, by omega⟩
      rw [hbl, hrd] at hp
      exact (hblack_reach _ _).trans hp
  exact (hreach_all u).symm.trans (hreach_all v)

/-! ### Pairwise Vertex-Disjointness of the Four C-Path Families -/

/-- Auxiliary box-membership lemma for `cPathFun`: every vertex in the range of `cPathFun` is
either a black vertex on rows `{rTop, rBot}` with column in `[cWall, cWall + h]` (if `goRight`)
or `[cWall - h, cWall]` (if `¬ goRight`), or a red vertex in `Set.range redOf`. -/
theorem mem_range_cPathFun {n₁ n₂ b₁ b₂ : ℕ}
    {rTop rBot : Fin (n₁ + 1)} {cWall : ℕ} {goRight : Bool}
    {redOf : Fin (b₁ - 2) → BrickwallVertex n₁ n₂ b₁ b₂}
    {hcBound : ∀ d ≤ (b₂ - 1) / 2,
      (if goRight then cWall + d else cWall - d) < n₂ * (b₂ - 1) + 1}
    {v : BrickwallVertex n₁ n₂ b₁ b₂}
    (hv : v ∈ Set.range (cPathFun rTop rBot cWall goRight redOf hcBound)) :
    (∃ r c, v = .black r c ∧ (r = rTop ∨ r = rBot) ∧
      (if goRight then cWall ≤ c.1 ∧ c.1 ≤ cWall + (b₂ - 1) / 2
       else cWall - (b₂ - 1) / 2 ≤ c.1 ∧ c.1 ≤ cWall)) ∨
    v ∈ Set.range redOf := by
  rcases hv with ⟨i, rfl⟩
  simp only [cPathFun]
  by_cases h1 : i.1 ≤ (b₂ - 1) / 2
  · simp only [h1, dite_true]
    left
    refine ⟨rTop, _, rfl, Or.inl rfl, ?_⟩
    cases goRight <;> (dsimp; omega)
  · simp only [h1, dite_false]
    by_cases h2 : i.1 < (b₂ - 1) / 2 + 1 + (b₁ - 2)
    · simp only [h2, dite_true]
      right
      exact ⟨⟨i.1 - ((b₂ - 1) / 2 + 1), by omega⟩, rfl⟩
    · simp only [h2, dite_false]
      left
      refine ⟨rBot, _, rfl, Or.inr rfl, ?_⟩
      cases goRight <;> (dsimp; omega)

/-- Product of two `List.finRange` lists has no duplicates. -/
theorem nodup_finProd {a b : ℕ} :
    ((List.finRange a).flatMap fun x ↦ (List.finRange b).map fun y ↦ (x, y)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun x _ ↦ (List.nodup_finRange b).map (fun _ _ h ↦ (Prod.mk.inj h).2), ?_⟩
  exact (List.nodup_finRange a).imp fun {x₁ x₂} hne p hp₁ hp₂ ↦ by
    rcases List.mem_map.mp hp₁ with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hp₂ with ⟨_, _, h⟩
    exact hne (Prod.mk.inj h).1.symm

/-- Casting a `pathGraph` homomorphism across a length equality preserves injectivity. -/
theorem cast_hom_inj {V : Type*} {G : SimpleGraph V} {M₁ M₂ : ℕ} (hEq : M₁ = M₂)
    (φ : pathGraph M₂ →g G) (hinj : Function.Injective φ) :
    Function.Injective (hEq ▸ φ : pathGraph M₁ →g G) := by
  subst hEq; exact hinj

/-- Build the 4 pairwise vertex-disjoint C-path lists (`0`: evenRight, `1`: evenLeft,
`2`: oddLeft, `3`: oddRight), each path having `b₁ + b₂ - 1` vertices (`≤ b₁ + b₂`). -/
@[expose] def brickwallCPaths {n₁ n₂ b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 3 ≤ b₂) (hodd : Odd b₂) :
    Fin 4 → List (Σ L : ℕ, {φ : pathGraph (L + 1) →g brickwallGraph n₁ n₂ b₁ b₂ //
      Function.Injective φ}) :=
  let h := (b₂ - 1) / 2
  let L := 2 * (h + 1) + (b₁ - 2) - 1
  have hL : L + 1 = 2 * (h + 1) + (b₁ - 2) := by omega
  let wrap (φ : pathGraph (2 * (h + 1) + (b₁ - 2)) →g brickwallGraph n₁ n₂ b₁ b₂)
      (hinj : Function.Injective φ) :
      Σ L' : ℕ, {ψ : pathGraph (L' + 1) →g brickwallGraph n₁ n₂ b₁ b₂ // Function.Injective ψ} :=
    ⟨L, ⟨hL ▸ φ, cast_hom_inj hL φ hinj⟩⟩
  fun idx ↦
    match idx.1 with
    | 0 =>
      ((List.finRange ((n₁ + 1) / 2)).flatMap fun ℓ ↦
        (List.finRange n₂).map fun j ↦ (ℓ, j)).map fun p ↦
        let P := evenRightPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd p.1 p.2
        wrap P.1 P.2.1
    | 1 =>
      ((List.finRange ((n₁ + 1) / 2)).flatMap fun ℓ ↦
        (List.finRange n₂).map fun j ↦ (ℓ, j)).map fun p ↦
        let P := evenLeftPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd p.1 p.2
        wrap P.1 P.2.1
    | 2 =>
      ((List.finRange (n₁ / 2)).flatMap fun ℓ ↦
        (List.finRange n₂).map fun j ↦ (ℓ, j)).map fun p ↦
        let P := oddLeftPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd p.1 p.2
        wrap P.1 P.2.1
    | _ =>
      ((List.finRange (n₁ / 2)).flatMap fun ℓ ↦
        (List.finRange n₂).map fun j ↦ (ℓ, j)).map fun p ↦
        let P := oddRightPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd p.1 p.2
        wrap P.1 P.2.1

/-- Family `0` of `brickwallCPaths` (`evenRightPath`). -/
theorem brickwallCPaths_zero {n₁ n₂ b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 3 ≤ b₂) (hodd : Odd b₂) :
    brickwallCPaths (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ⟨0, by omega⟩ =
      let h := (b₂ - 1) / 2
      let L := 2 * (h + 1) + (b₁ - 2) - 1
      have hL : L + 1 = 2 * (h + 1) + (b₁ - 2) := by omega
      ((List.finRange ((n₁ + 1) / 2)).flatMap fun ℓ ↦
        (List.finRange n₂).map fun j ↦ (ℓ, j)).map fun p ↦
        let P := evenRightPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd p.1 p.2
        let φ : pathGraph (2 * (h + 1) + (b₁ - 2)) →g brickwallGraph n₁ n₂ b₁ b₂ := P.1
        ⟨L, ⟨hL ▸ φ, cast_hom_inj hL φ P.2.1⟩⟩ := by rfl

/-- Family `1` of `brickwallCPaths` (`evenLeftPath`). -/
theorem brickwallCPaths_one {n₁ n₂ b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 3 ≤ b₂) (hodd : Odd b₂) :
    brickwallCPaths (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ⟨1, by omega⟩ =
      let h := (b₂ - 1) / 2
      let L := 2 * (h + 1) + (b₁ - 2) - 1
      have hL : L + 1 = 2 * (h + 1) + (b₁ - 2) := by omega
      ((List.finRange ((n₁ + 1) / 2)).flatMap fun ℓ ↦
        (List.finRange n₂).map fun j ↦ (ℓ, j)).map fun p ↦
        let P := evenLeftPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd p.1 p.2
        let φ : pathGraph (2 * (h + 1) + (b₁ - 2)) →g brickwallGraph n₁ n₂ b₁ b₂ := P.1
        ⟨L, ⟨hL ▸ φ, cast_hom_inj hL φ P.2.1⟩⟩ := by rfl

/-- Family `2` of `brickwallCPaths` (`oddLeftPath`). -/
theorem brickwallCPaths_two {n₁ n₂ b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 3 ≤ b₂) (hodd : Odd b₂) :
    brickwallCPaths (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ⟨2, by omega⟩ =
      let h := (b₂ - 1) / 2
      let L := 2 * (h + 1) + (b₁ - 2) - 1
      have hL : L + 1 = 2 * (h + 1) + (b₁ - 2) := by omega
      ((List.finRange (n₁ / 2)).flatMap fun ℓ ↦
        (List.finRange n₂).map fun j ↦ (ℓ, j)).map fun p ↦
        let P := oddLeftPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd p.1 p.2
        let φ : pathGraph (2 * (h + 1) + (b₁ - 2)) →g brickwallGraph n₁ n₂ b₁ b₂ := P.1
        ⟨L, ⟨hL ▸ φ, cast_hom_inj hL φ P.2.1⟩⟩ := by rfl

/-- Family `3` of `brickwallCPaths` (`oddRightPath`). -/
theorem brickwallCPaths_three {n₁ n₂ b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 3 ≤ b₂) (hodd : Odd b₂) :
    brickwallCPaths (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd ⟨3, by omega⟩ =
      let h := (b₂ - 1) / 2
      let L := 2 * (h + 1) + (b₁ - 2) - 1
      have hL : L + 1 = 2 * (h + 1) + (b₁ - 2) := by omega
      ((List.finRange (n₁ / 2)).flatMap fun ℓ ↦
        (List.finRange n₂).map fun j ↦ (ℓ, j)).map fun p ↦
        let P := oddRightPath (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd p.1 p.2
        let φ : pathGraph (2 * (h + 1) + (b₁ - 2)) →g brickwallGraph n₁ n₂ b₁ b₂ := P.1
        ⟨L, ⟨hL ▸ φ, cast_hom_inj hL φ P.2.1⟩⟩ := by rfl

/-- Every C-path in `brickwallCPaths` has at most `b₁ + b₂` vertices. -/
theorem brickwallCPaths_len {n₁ n₂ b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 3 ≤ b₂) (hodd : Odd b₂) (idx : Fin 4) :
    ∀ s ∈ brickwallCPaths (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd idx, s.1 + 1 ≤ b₁ + b₂ := by
  intro s hs
  have h2h : 2 * ((b₂ - 1) / 2) = b₂ - 1 := by rcases hodd with ⟨k, rfl⟩; omega
  fin_cases idx <;>
    (simp only [brickwallCPaths] at hs; rcases List.mem_map.mp hs with ⟨_, _, rfl⟩; dsimp; omega)

/-- C-paths within each of the 4 families of `brickwallCPaths` are pairwise
vertex-disjoint. -/
theorem brickwallCPaths_pairwise_disjoint {n₁ n₂ b₁ b₂ : ℕ}
    (hb₁ : 2 ≤ b₁) (hb₂ : 3 ≤ b₂) (hodd : Odd b₂) (idx : Fin 4) :
    (brickwallCPaths (n₁ := n₁) (n₂ := n₂) hb₁ hb₂ hodd idx).Pairwise fun s₁ s₂ ↦
      Disjoint (Set.range s₁.2.1) (Set.range s₂.2.1) := by
  have hpos : 1 ≤ (b₂ - 1) / 2 := by rcases hodd with ⟨k, rfl⟩; omega
  have hrange_eq : ∀ {M₁ M₂ : ℕ} (hEq : M₁ = M₂)
      (φ : pathGraph M₂ →g brickwallGraph n₁ n₂ b₁ b₂),
      Set.range (hEq ▸ φ : pathGraph M₁ →g brickwallGraph n₁ n₂ b₁ b₂) = Set.range φ := by
    intro M₁ M₂ hEq φ; subst hEq; rfl
  have hM : 2 * ((b₂ - 1) / 2 + 1) + (b₁ - 2) - 1 + 1 =
      2 * ((b₂ - 1) / 2 + 1) + (b₁ - 2) := by omega
  fin_cases idx
  · -- Class 0: evenRight `(ℓ, j)` -> row `2ℓ, 2ℓ+1`, cols `[2jh, (2j+1)h]`, wall `redEven ℓ j`
    simp only [brickwallCPaths, List.pairwise_map]
    refine nodup_finProd.imp fun {p₁ p₂} hne ↦ ?_
    rw [hrange_eq hM, hrange_eq hM, Set.disjoint_left]
    intro v hv₁ hv₂
    rcases hv₁ with ⟨i₁, hi₁⟩
    rcases hv₂ with ⟨i₂, hi₂⟩
    have hm1 :=
      mem_range_cPathFun ⟨i₁, ((evenRightPath hb₁ hb₂ hodd p₁.1 p₁.2).2.2 i₁).symm.trans hi₁⟩
    have hm2 :=
      mem_range_cPathFun ⟨i₂, ((evenRightPath hb₁ hb₂ hodd p₂.1 p₂.2).2.2 i₂).symm.trans hi₂⟩
    rcases hm1 with ⟨r₁, c₁, rfl, hr₁, hc₁⟩ | ⟨t₁, ht₁⟩ <;>
      rcases hm2 with ⟨r₂, c₂, hEq, hr₂, hc₂⟩ | ⟨t₂, ht₂⟩
    · rcases BrickwallVertex.black.inj hEq with ⟨rfl, rfl⟩
      dsimp at hr₁ hr₂ hc₁ hc₂
      have hℓ : p₁.1 = p₂.1 := Fin.ext (by rcases hr₁ with rfl | rfl <;> rcases hr₂ with h | h <;>
        (have := congrArg Fin.val h; dsimp at this; omega))
      have hj : p₁.2 = p₂.2 := Fin.ext (by nlinarith)
      exact hne (Prod.ext hℓ hj)
    · cases ht₂
    · cases ht₁; cases hEq
    · have hEq := ht₁.trans ht₂.symm
      rcases BrickwallVertex.redEven.inj hEq with ⟨hℓ, hj, -⟩
      exact hne (Prod.ext hℓ (Fin.ext (congrArg (Fin.val (n := n₂ + 1)) hj)))
  · -- Class 1: evenLeft `(ℓ, j)` -> row `2ℓ, 2ℓ+1`, cols `[(2j+1)h, 2(j+1)h]`
    simp only [brickwallCPaths, List.pairwise_map]
    refine nodup_finProd.imp fun {p₁ p₂} hne ↦ ?_
    rw [hrange_eq hM, hrange_eq hM, Set.disjoint_left]
    intro v hv₁ hv₂
    rcases hv₁ with ⟨i₁, hi₁⟩
    rcases hv₂ with ⟨i₂, hi₂⟩
    have hm1 :=
      mem_range_cPathFun ⟨i₁, ((evenLeftPath hb₁ hb₂ hodd p₁.1 p₁.2).2.2 i₁).symm.trans hi₁⟩
    have hm2 :=
      mem_range_cPathFun ⟨i₂, ((evenLeftPath hb₁ hb₂ hodd p₂.1 p₂.2).2.2 i₂).symm.trans hi₂⟩
    rcases hm1 with ⟨r₁, c₁, rfl, hr₁, hc₁⟩ | ⟨t₁, ht₁⟩ <;>
      rcases hm2 with ⟨r₂, c₂, hEq, hr₂, hc₂⟩ | ⟨t₂, ht₂⟩
    · rcases BrickwallVertex.black.inj hEq with ⟨rfl, rfl⟩
      dsimp at hr₁ hr₂ hc₁ hc₂
      have hℓ : p₁.1 = p₂.1 := Fin.ext (by rcases hr₁ with rfl | rfl <;> rcases hr₂ with h | h <;>
        (have := congrArg Fin.val h; dsimp at this; omega))
      have hj : p₁.2 = p₂.2 := Fin.ext (by
        have h1 : (2 * p₁.2.1 + 1) * ((b₂ - 1) / 2) ≤ c₁.1 := by
          have : 2 * (p₁.2.1 + 1) * ((b₂ - 1) / 2) - (b₂ - 1) / 2 =
            (2 * p₁.2.1 + 1) * ((b₂ - 1) / 2) := by
            have : 2 * (p₁.2.1 + 1) * ((b₂ - 1) / 2) =
              (2 * p₁.2.1 + 1) * ((b₂ - 1) / 2) + (b₂ - 1) / 2 := by ring
            omega
          omega
        have h2 : (2 * p₂.2.1 + 1) * ((b₂ - 1) / 2) ≤ c₁.1 := by
          have : 2 * (p₂.2.1 + 1) * ((b₂ - 1) / 2) - (b₂ - 1) / 2 =
            (2 * p₂.2.1 + 1) * ((b₂ - 1) / 2) := by
            have : 2 * (p₂.2.1 + 1) * ((b₂ - 1) / 2) =
              (2 * p₂.2.1 + 1) * ((b₂ - 1) / 2) + (b₂ - 1) / 2 := by ring
            omega
          omega
        nlinarith)
      exact hne (Prod.ext hℓ hj)
    · cases ht₂
    · cases ht₁; cases hEq
    · have hEq := ht₁.trans ht₂.symm
      rcases BrickwallVertex.redEven.inj hEq with ⟨hℓ, hj, -⟩
      have hjval := congrArg Fin.val hj
      dsimp at hjval
      exact hne (Prod.ext hℓ (Fin.ext (by omega)))
  · -- Class 2: oddLeft `(ℓ, j)` -> row `2ℓ+1, 2ℓ+2`, cols `[2jh, (2j+1)h]`, wall `redOdd ℓ j`
    simp only [brickwallCPaths, List.pairwise_map]
    refine nodup_finProd.imp fun {p₁ p₂} hne ↦ ?_
    rw [hrange_eq hM, hrange_eq hM, Set.disjoint_left]
    intro v hv₁ hv₂
    rcases hv₁ with ⟨i₁, hi₁⟩
    rcases hv₂ with ⟨i₂, hi₂⟩
    have hm1 :=
      mem_range_cPathFun ⟨i₁, ((oddLeftPath hb₁ hb₂ hodd p₁.1 p₁.2).2.2 i₁).symm.trans hi₁⟩
    have hm2 :=
      mem_range_cPathFun ⟨i₂, ((oddLeftPath hb₁ hb₂ hodd p₂.1 p₂.2).2.2 i₂).symm.trans hi₂⟩
    rcases hm1 with ⟨r₁, c₁, rfl, hr₁, hc₁⟩ | ⟨t₁, ht₁⟩ <;>
      rcases hm2 with ⟨r₂, c₂, hEq, hr₂, hc₂⟩ | ⟨t₂, ht₂⟩
    · rcases BrickwallVertex.black.inj hEq with ⟨rfl, rfl⟩
      dsimp at hr₁ hr₂ hc₁ hc₂
      have hℓ : p₁.1 = p₂.1 := Fin.ext (by rcases hr₁ with rfl | rfl <;> rcases hr₂ with h | h <;>
        (have := congrArg Fin.val h; dsimp at this; omega))
      have hj : p₁.2 = p₂.2 := Fin.ext (by
        have h1 : 2 * p₁.2.1 * ((b₂ - 1) / 2) ≤ c₁.1 := by
          have : (2 * p₁.2.1 + 1) * ((b₂ - 1) / 2) =
              2 * p₁.2.1 * ((b₂ - 1) / 2) + (b₂ - 1) / 2 := by ring
          omega
        have h2 : 2 * p₂.2.1 * ((b₂ - 1) / 2) ≤ c₁.1 := by
          have : (2 * p₂.2.1 + 1) * ((b₂ - 1) / 2) =
              2 * p₂.2.1 * ((b₂ - 1) / 2) + (b₂ - 1) / 2 := by ring
          omega
        nlinarith)
      exact hne (Prod.ext hℓ hj)
    · cases ht₂
    · cases ht₁; cases hEq
    · have hEq := ht₁.trans ht₂.symm
      rcases BrickwallVertex.redOdd.inj hEq with ⟨hℓ, hj, -⟩
      exact hne (Prod.ext hℓ hj)
  · -- Class 3: oddRight `(ℓ, j)` -> row `2ℓ+1, 2ℓ+2`, cols `[(2j+1)h, 2(j+1)h]`, wall `redOdd ℓ j`
    simp only [brickwallCPaths, List.pairwise_map]
    refine nodup_finProd.imp fun {p₁ p₂} hne ↦ ?_
    rw [hrange_eq hM, hrange_eq hM, Set.disjoint_left]
    intro v hv₁ hv₂
    rcases hv₁ with ⟨i₁, hi₁⟩
    rcases hv₂ with ⟨i₂, hi₂⟩
    have hm1 :=
      mem_range_cPathFun ⟨i₁, ((oddRightPath hb₁ hb₂ hodd p₁.1 p₁.2).2.2 i₁).symm.trans hi₁⟩
    have hm2 :=
      mem_range_cPathFun ⟨i₂, ((oddRightPath hb₁ hb₂ hodd p₂.1 p₂.2).2.2 i₂).symm.trans hi₂⟩
    rcases hm1 with ⟨r₁, c₁, rfl, hr₁, hc₁⟩ | ⟨t₁, ht₁⟩ <;>
      rcases hm2 with ⟨r₂, c₂, hEq, hr₂, hc₂⟩ | ⟨t₂, ht₂⟩
    · rcases BrickwallVertex.black.inj hEq with ⟨rfl, rfl⟩
      dsimp at hr₁ hr₂ hc₁ hc₂
      have hℓ : p₁.1 = p₂.1 := Fin.ext (by rcases hr₁ with rfl | rfl <;> rcases hr₂ with h | h <;>
        (have := congrArg Fin.val h; dsimp at this; omega))
      have hj : p₁.2 = p₂.2 := Fin.ext (by nlinarith)
      exact hne (Prod.ext hℓ hj)
    · cases ht₂
    · cases ht₁; cases hEq
    · have hEq := ht₁.trans ht₂.symm
      rcases BrickwallVertex.redOdd.inj hEq with ⟨hℓ, hj, -⟩
      exact hne (Prod.ext hℓ hj)

end Papers.arxiv_2402_02403
