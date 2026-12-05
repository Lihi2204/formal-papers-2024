module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Archit Chauhan, Samir Datta, Chetan Gupta,
   Vimal Raj Sharma, "The Even-Path Problem in Directed Single-Crossing-Minor-Free Graphs",
   arXiv:2407.00237, https://arxiv.org/abs/2407.00237. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00237.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Section 3.1 (`lem:par_mim_net_correct` Parts 2 & 3): 3-Clique-Sum Planarity and Treewidth

This module formalizes Parts 2 and 3 of `Lemma lem:par_mim_net_correct` (`main.tex:826-838`) of
`arXiv:2407.00237`: preservation of Wagner planarity under 3-clique-sums whose shared triangle lies
on a common face of each summand (`addCliqueAndApex`), and preservation of treewidth bounds via
`SimpleGraph.HasTreewidthLe.cliqueSum` and `SimpleGraph.treewidth_cliqueSum`.

## Main results

* `Papers.arxiv_2407_00237.isWagnerPlanar_cliqueSum_of_apex`: `lem:par_mim_net_correct` Part 2.
* `Papers.arxiv_2407_00237.hasTreewidthLe_dirAmalg` and
  `Papers.arxiv_2407_00237.treewidth_cliqueSum_eq`: `lem:par_mim_net_correct` Part 3.
-/

public section

namespace Papers.arxiv_2407_00237

open SimpleGraph

section CliqueSumPlanarity

variable {V₁ V₂ : Type*}

private lemma fin3_cases_of_ne {a b : Fin 3} (h : a ≠ b) (x : Fin 3) :
    x = a ∨ x = b ∨ x = thirdFin3 a b := by
  fin_cases a <;> fin_cases b <;> fin_cases x <;> simp_all [thirdFin3_eq_ite]

/-- Helper for `lem:par_mim_net_correct` Part 2: restricting a branch-set minor model of `H` in
`cliqueSum g₁ g₂` to side `1` when every branch set meets `range amalgInl`, preserving the exact
preimage branch sets `{x : V₁ | amalgInl g₁ g₂ x ∈ B w}`. -/
private lemma isMinorModel_left_of_cliqueSum {U : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} {g₁ : Copy (completeGraph U) H₁} {g₂ : Copy (completeGraph U) H₂}
    {W : Type*} {H : SimpleGraph W} {B : W → Set (Quotient (amalgSetoid g₁ g₂))}
    (hB : H.IsMinorModel (SimpleGraph.cliqueSum g₁ g₂) B)
    (hall : ∀ w : W, (B w ∩ Set.range (amalgInl g₁ g₂)).Nonempty) :
    H.IsMinorModel H₁ (fun w ↦ {x : V₁ | amalgInl g₁ g₂ x ∈ B w}) := by
  let B' : W → Set V₁ := fun w ↦ {x : V₁ | amalgInl g₁ g₂ x ∈ B w}
  have hinjL := SimpleGraph.amalgInl_injective g₁.injective g₂.injective
  have hne : ∀ w : W, (B' w).Nonempty := fun w ↦ by
    obtain ⟨_, hmem, x, rfl⟩ := hall w
    exact ⟨x, hmem⟩
  have hdisj : Pairwise (fun w₁ w₂ ↦ Disjoint (B' w₁) (B' w₂)) := fun w₁ w₂ hne12 ↦ by
    dsimp only
    rw [Set.disjoint_left]
    intro x hx1 hx2
    exact Set.disjoint_left.mp (hB.disjoint hne12) hx1 hx2
  -- Key shortcut helper: any walk in `B w` between `amalgInl x` and `amalgInl y` stays in `B' w`
  -- by shortcutting excursions into `V₂ \ S` across the clique `range g₁`!
  have hconn : ∀ w : W, (H₁.induce (B' w)).Connected := by
    intro w
    have : Nonempty (B' w) := ⟨⟨(hne w).choose, (hne w).choose_spec⟩⟩
    refine SimpleGraph.Connected.mk ?_
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨p⟩ := (hB.connected w).preconnected ⟨amalgInl g₁ g₂ x, hx⟩ ⟨amalgInl g₁ g₂ y, hy⟩
    have hwalk : ∀ n : ℕ, ∀ {a b : B w} (q : ((SimpleGraph.cliqueSum g₁ g₂).induce (B w)).Walk a b),
        q.length = n → ∀ {xa xb : V₁} (ha : a.1 = amalgInl g₁ g₂ xa) (hb : b.1 = amalgInl g₁ g₂ xb),
        (H₁.induce (B' w)).Reachable ⟨xa, by simp [B', ← ha]⟩ ⟨xb, by simp [B', ← hb]⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        intro a b q hlen xa xb ha hb
        cases q with
        | nil =>
          have hEq : xa = xb := hinjL (ha.symm.trans hb)
          subst hEq; exact SimpleGraph.Reachable.refl _
        | @cons _ c _ hab rest =>
          by_cases hcL : ∃ xc : V₁, c.1 = amalgInl g₁ g₂ xc
          · obtain ⟨xc, hceq⟩ := hcL
            have hstep : H₁.Adj xa xc := by
              have h1 : (SimpleGraph.cliqueSum g₁ g₂).Adj
                  (SimpleGraph.cliqueSumInlEmbedding g₁ g₂ xa)
                  (SimpleGraph.cliqueSumInlEmbedding g₁ g₂ xc) := by
                rw [SimpleGraph.cliqueSumInlEmbedding_apply,
                  SimpleGraph.cliqueSumInlEmbedding_apply, ← ha, ← hceq]
                exact hab
              exact (SimpleGraph.cliqueSumInlEmbedding g₁ g₂).map_rel_iff.mp h1
            have hlt : rest.length < n := by rw [← hlen]; simp
            exact (SimpleGraph.Adj.reachable (show (H₁.induce (B' w)).Adj ⟨xa, by simp [B', ← ha]⟩
              ⟨xc, by simp [B', ← hceq]⟩ from hstep)).trans
              (ih rest.length hlt rest rfl hceq hb)
          · -- `c.1` lies strictly in `V₂ \ S`, so `a.1 ∈ hSumSep` and `rest` must re-enter
            -- `range amalgInl` at some vertex `d` along `rest`!
            have ha_sep : ∃ u : U, xa = g₁ u := by
              have h1 : (SimpleGraph.cliqueSum g₁ g₂).Adj a.1 c.1 := hab
              rw [SimpleGraph.hSum_adj_iff] at h1
              rcases h1 with ⟨p, q, _, _, hq⟩ | ⟨p, _, _, hp, _⟩
              · exact absurd ⟨q, hq.symm⟩ hcL
              · rw [ha] at hp
                obtain ⟨u, hu, _⟩ :=
                  (SimpleGraph.amalgInl_eq_amalgInr_iff g₁.injective g₂.injective).mp hp.symm
                exact ⟨u, hu.symm⟩
            -- Find the first vertex along `rest` that lies in `range amalgInl`.
            have hfind : ∀ (m : ℕ) {z : B w}
                (r : ((SimpleGraph.cliqueSum g₁ g₂).induce (B w)).Walk z b),
                r.length = m → (¬ ∃ x, z.1 = amalgInl g₁ g₂ x) →
                ∃ (u : U) (d : B w) (r₂ : ((SimpleGraph.cliqueSum g₁ g₂).induce (B w)).Walk d b),
                  d.1 = amalgInl g₁ g₂ (g₁ u) ∧ r₂.length < m := by
              intro m
              induction m with
              | zero =>
                intro z r hm hz
                cases r with
                | nil => exact absurd ⟨xb, hb⟩ hz
                | cons _ _ => simp at hm
              | succ m' ihm =>
                intro z r hm hz
                cases r with
                | nil => simp at hm
                | @cons _ d _ hzd r' =>
                  by_cases hdL : ∃ xd : V₁, d.1 = amalgInl g₁ g₂ xd
                  · obtain ⟨xd, hdeq⟩ := hdL
                    have hd_sep : ∃ u : U, xd = g₁ u := by
                      have h1 : (SimpleGraph.cliqueSum g₁ g₂).Adj z.1 d.1 := hzd
                      rw [SimpleGraph.hSum_adj_iff] at h1
                      rcases h1 with ⟨p, _, _, hp, _⟩ | ⟨_, q, _, _, hq⟩
                      · exact absurd ⟨p, hp.symm⟩ hz
                      · rw [hdeq] at hq
                        obtain ⟨u, hu, _⟩ :=
                          (SimpleGraph.amalgInl_eq_amalgInr_iff
                            g₁.injective g₂.injective).mp hq.symm
                        exact ⟨u, hu.symm⟩
                    obtain ⟨u, rfl⟩ := hd_sep
                    exact ⟨u, d, r', hdeq, by simp at hm; omega⟩
                  · obtain ⟨u, d', r₂, hd', hlt⟩ := ihm r' (by simp at hm; omega) hdL
                    exact ⟨u, d', r₂, hd', by omega⟩
            obtain ⟨u₁, rfl⟩ := ha_sep
            obtain ⟨u₂, d, r₂, hdeq, hlt_r⟩ := hfind rest.length rest rfl hcL
            have hstep : (H₁.induce (B' w)).Reachable ⟨g₁ u₁, by simp [B', ← ha]⟩
                ⟨g₁ u₂, by simp [B', ← hdeq]⟩ := by
              by_cases hu : u₁ = u₂
              · subst hu; exact SimpleGraph.Reachable.refl _
              · exact SimpleGraph.Adj.reachable (g₁.toHom.map_rel hu)
            have hlt : r₂.length < n := by rw [← hlen]; simp; omega
            exact hstep.trans (ih r₂.length hlt r₂ rfl hdeq hb)
    exact hwalk p.length p rfl rfl rfl
  have hadj : ∀ ⦃w₁ w₂ : W⦄, H.Adj w₁ w₂ → ∃ x ∈ B' w₁, ∃ y ∈ B' w₂, H₁.Adj x y := by
    intro w₁ w₂ hw
    obtain ⟨a, ha, b, hb, hab⟩ := hB.exists_adj hw
    rw [SimpleGraph.hSum_adj_iff] at hab
    rcases hab with ⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, _, rfl, rfl⟩
    · exact ⟨x, ha, y, hb, hxy⟩
    · -- Both `B w₁` and `B w₂` contain vertices of `V₁` AND vertices of `V₂`; by connectivity, each
      -- meets the separator `range g₁`!
      have hmeet_sep : ∀ w : W, ∀ r : V₂, amalgInr g₁ g₂ r ∈ B w → ∃ u : U, g₁ u ∈ B' w := by
        intro w r hz
        by_cases hL : ∃ x₁ : V₁, amalgInl g₁ g₂ x₁ = amalgInr g₁ g₂ r
        · obtain ⟨x₁, hx1⟩ := hL
          obtain ⟨u, hu, _⟩ :=
            (SimpleGraph.amalgInl_eq_amalgInr_iff g₁.injective g₂.injective).mp hx1
          refine ⟨u, ?_⟩
          have hu' : g₁ u = x₁ := hu
          change amalgInl g₁ g₂ (g₁ u) ∈ B w
          rw [hu', hx1]; exact hz
        · obtain ⟨x₁, hx1⟩ := hne w
          obtain ⟨p⟩ :=
            (hB.connected w).preconnected ⟨amalgInr g₁ g₂ r, hz⟩ ⟨amalgInl g₁ g₂ x₁, hx1⟩
          have hhit : ∀ {c e : B w} (q : ((SimpleGraph.cliqueSum g₁ g₂).induce (B w)).Walk c e),
              e.1 = amalgInl g₁ g₂ x₁ →
              (¬ ∃ x', amalgInl g₁ g₂ x' = c.1) → ∃ u : U, g₁ u ∈ B' w := by
            intro c e q
            induction q with
            | nil => intro he hc; exact absurd ⟨x₁, he.symm⟩ hc
            | @cons c d _ hcd rest ih =>
              intro he hc
              by_cases hd : ∃ xd : V₁, amalgInl g₁ g₂ xd = d.1
              · obtain ⟨xd, hdeq⟩ := hd
                have h1 : (SimpleGraph.cliqueSum g₁ g₂).Adj c.1 d.1 := hcd
                rw [SimpleGraph.hSum_adj_iff] at h1
                rcases h1 with ⟨p, _, _, hp, _⟩ | ⟨_, q, _, _, hq⟩
                · exact absurd ⟨p, hp⟩ hc
                · rw [← hdeq] at hq
                  obtain ⟨u, hu, _⟩ :=
                    (SimpleGraph.amalgInl_eq_amalgInr_iff g₁.injective g₂.injective).mp hq.symm
                  refine ⟨u, ?_⟩
                  have hu' : g₁ u = xd := hu
                  change amalgInl g₁ g₂ (g₁ u) ∈ B w
                  rw [hu', hdeq]; exact d.2
              · exact ih he hd
          exact hhit p rfl hL
      obtain ⟨u₁, hu1⟩ := hmeet_sep w₁ x ha
      obtain ⟨u₂, hu2⟩ := hmeet_sep w₂ y hb
      have hne_u : u₁ ≠ u₂ := fun h ↦
        Set.disjoint_left.mp (hdisj hw.ne) hu1 (h ▸ hu2)
      exact ⟨g₁ u₁, hu1, g₁ u₂, hu2, g₁.toHom.map_rel hne_u⟩
  exact ⟨hne, hconn, hdisj, hadj⟩

/-- Helper map underlying `cliqueSumSwapIso`. -/
private def cliqueSumSwapFun {U : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (g₁ : Copy (completeGraph U) H₁) (g₂ : Copy (completeGraph U) H₂) :
    Quotient (amalgSetoid g₁ g₂) → Quotient (amalgSetoid g₂ g₁) :=
  Quotient.lift (Sum.elim (amalgInr g₂ g₁) (amalgInl g₂ g₁)) (by
    intro a b hab
    have hab' : (amalgSetoid g₁ g₂).r a b := hab
    clear hab
    rw [SimpleGraph.amalgSetoid_rel_iff] at hab'
    induction hab' with
    | rel x y h =>
      rw [SimpleGraph.amalgRel_iff] at h
      obtain ⟨u, rfl, rfl⟩ := h
      exact (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr g₂ g₁ u).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2)

private lemma cliqueSumSwapFun_amalgInl {U : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (g₁ : Copy (completeGraph U) H₁) (g₂ : Copy (completeGraph U) H₂) (x : V₁) :
    cliqueSumSwapFun g₁ g₂ (amalgInl g₁ g₂ x) = amalgInr g₂ g₁ x := by
  rw [SimpleGraph.amalgInl_def]; rfl

private lemma cliqueSumSwapFun_amalgInr {U : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (g₁ : Copy (completeGraph U) H₁) (g₂ : Copy (completeGraph U) H₂) (y : V₂) :
    cliqueSumSwapFun g₁ g₂ (amalgInr g₁ g₂ y) = amalgInl g₂ g₁ y := by
  rw [SimpleGraph.amalgInr_def]; rfl

private lemma cliqueSumSwapFun_inv {U : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (g₁ : Copy (completeGraph U) H₁) (g₂ : Copy (completeGraph U) H₂)
    (q : Quotient (amalgSetoid g₁ g₂)) :
    cliqueSumSwapFun g₂ g₁ (cliqueSumSwapFun g₁ g₂ q) = q :=
  Quotient.inductionOn q fun s ↦ by
    cases s with
    | inl x =>
      have hmk : (⟦Sum.inl x⟧ : Quotient (amalgSetoid g₁ g₂)) = amalgInl g₁ g₂ x := by
        rw [SimpleGraph.amalgInl_def]
      rw [hmk, cliqueSumSwapFun_amalgInl, cliqueSumSwapFun_amalgInr]
    | inr y =>
      have hmk : (⟦Sum.inr y⟧ : Quotient (amalgSetoid g₁ g₂)) = amalgInr g₁ g₂ y := by
        rw [SimpleGraph.amalgInr_def]
      rw [hmk, cliqueSumSwapFun_amalgInr, cliqueSumSwapFun_amalgInl]

/-- Canonical swap isomorphism `cliqueSum g₁ g₂ ≃g cliqueSum g₂ g₁`. -/
private def cliqueSumSwapIso {U : Type*} {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (g₁ : Copy (completeGraph U) H₁) (g₂ : Copy (completeGraph U) H₂) :
    SimpleGraph.cliqueSum g₁ g₂ ≃g SimpleGraph.cliqueSum g₂ g₁ where
  toFun := cliqueSumSwapFun g₁ g₂
  invFun := cliqueSumSwapFun g₂ g₁
  left_inv := cliqueSumSwapFun_inv g₁ g₂
  right_inv := cliqueSumSwapFun_inv g₂ g₁
  map_rel_iff' := by
    intro x y
    rw [SimpleGraph.hSum_adj_iff, SimpleGraph.hSum_adj_iff]
    constructor
    · rintro (⟨a, b, hab, ha, hb⟩ | ⟨a, b, hab, ha, hb⟩)
      · right
        have hx : amalgInr g₁ g₂ a = x := by
          rw [← cliqueSumSwapFun_amalgInl g₂ g₁ a]
          exact (congrArg (cliqueSumSwapFun g₂ g₁) ha).trans (cliqueSumSwapFun_inv g₁ g₂ x)
        have hy : amalgInr g₁ g₂ b = y := by
          rw [← cliqueSumSwapFun_amalgInl g₂ g₁ b]
          exact (congrArg (cliqueSumSwapFun g₂ g₁) hb).trans (cliqueSumSwapFun_inv g₁ g₂ y)
        exact ⟨a, b, hab, hx, hy⟩
      · left
        have hx : amalgInl g₁ g₂ a = x := by
          rw [← cliqueSumSwapFun_amalgInr g₂ g₁ a]
          exact (congrArg (cliqueSumSwapFun g₂ g₁) ha).trans (cliqueSumSwapFun_inv g₁ g₂ x)
        have hy : amalgInl g₁ g₂ b = y := by
          rw [← cliqueSumSwapFun_amalgInr g₂ g₁ b]
          exact (congrArg (cliqueSumSwapFun g₂ g₁) hb).trans (cliqueSumSwapFun_inv g₁ g₂ y)
        exact ⟨a, b, hab, hx, hy⟩
    · rintro (⟨a, b, hab, rfl, rfl⟩ | ⟨a, b, hab, rfl, rfl⟩)
      · exact Or.inr ⟨a, b, hab, (cliqueSumSwapFun_amalgInl g₁ g₂ a).symm,
          (cliqueSumSwapFun_amalgInl g₁ g₂ b).symm⟩
      · exact Or.inl ⟨a, b, hab, (cliqueSumSwapFun_amalgInr g₁ g₂ a).symm,
          (cliqueSumSwapFun_amalgInr g₁ g₂ b).symm⟩

/-- Symmetric right-side restriction helper for `cliqueSum g₁ g₂`. -/
private lemma isMinorModel_right_of_cliqueSum {U : Type*} {H₁ : SimpleGraph V₁}
    {H₂ : SimpleGraph V₂} {g₁ : Copy (completeGraph U) H₁} {g₂ : Copy (completeGraph U) H₂}
    {W : Type*} {H : SimpleGraph W} {B : W → Set (Quotient (amalgSetoid g₁ g₂))}
    (hB : H.IsMinorModel (SimpleGraph.cliqueSum g₁ g₂) B)
    (hall : ∀ w : W, (B w ∩ Set.range (amalgInr g₁ g₂)).Nonempty) :
    H.IsMinorModel H₂ (fun w ↦ {y : V₂ | amalgInr g₁ g₂ y ∈ B w}) := by
  let swap := cliqueSumSwapIso g₁ g₂
  have hB' : H.IsMinorModel (SimpleGraph.cliqueSum g₂ g₁) (fun w ↦ swap '' B w) := by
    refine ⟨fun w ↦ (hB.nonempty w).image swap, fun w ↦ ?_, ?_, ?_⟩
    · have hc := hB.connected w
      let e : ((SimpleGraph.cliqueSum g₁ g₂).induce (B w)) ≃g
          ((SimpleGraph.cliqueSum g₂ g₁).induce (swap '' B w)) :=
        { toFun := fun x ↦ ⟨swap x.1, ⟨x.1, x.2, rfl⟩⟩
          invFun := fun y ↦ ⟨swap.symm y.1, by
            obtain ⟨z, hz, hy⟩ := y.2; simpa [← hy] using hz⟩
          left_inv := fun x ↦ Subtype.ext (swap.symm_apply_apply x.1)
          right_inv := fun y ↦ Subtype.ext (swap.apply_symm_apply y.1)
          map_rel_iff' := fun {x y} ↦ swap.map_rel_iff }
      exact (e.connected_iff).mp hc
    · intro w₁ w₂ hne
      rw [Set.disjoint_left]
      rintro _ ⟨x, hx1, rfl⟩ ⟨y, hy2, hxy⟩
      exact Set.disjoint_left.mp (hB.disjoint hne) hx1 (swap.injective hxy ▸ hy2)
    · intro w₁ w₂ hw
      obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj hw
      exact ⟨swap x, ⟨x, hx, rfl⟩, swap y, ⟨y, hy, rfl⟩, swap.map_rel_iff.mpr hxy⟩
  have hswapR : ∀ y : V₂, swap (amalgInr g₁ g₂ y) = amalgInl g₂ g₁ y :=
    cliqueSumSwapFun_amalgInr g₁ g₂
  have hres := isMinorModel_left_of_cliqueSum hB' (fun w ↦ by
    obtain ⟨z, hz, y, rfl⟩ := hall w
    exact ⟨amalgInl g₂ g₁ y, ⟨amalgInr g₁ g₂ y, hz, hswapR y⟩, y, rfl⟩)
  have heq : (fun w ↦ {y : V₂ | amalgInl g₂ g₁ y ∈ swap '' B w}) =
      (fun w ↦ {y : V₂ | amalgInr g₁ g₂ y ∈ B w}) := by
    ext w y
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨z, hz, hzy⟩
      have : z = amalgInr g₁ g₂ y := swap.injective (hzy.trans (hswapR y).symm)
      rwa [← this]
    · intro hy
      exact ⟨amalgInr g₁ g₂ y, hy, hswapR y⟩
  rwa [heq] at hres

/-- Helper: lift a `K_{3,3}` minor in `cliqueSum g₁ g₂` into `addCliqueAndApex H₁` whenever one
branch set `w_apex` has every neighbor meeting `S = {g₁ 0, g₁ 1, g₁ 2}` and all other 5 branch
sets meet `range amalgInl`. -/
private lemma isMinor_apex_left_of_cliqueSum {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    {g₁ : Copy (completeGraph (Fin 3)) H₁} {g₂ : Copy (completeGraph (Fin 3)) H₂}
    {W : Type*} {H : SimpleGraph W} {B : W → Set (Quotient (amalgSetoid g₁ g₂))}
    (hB : H.IsMinorModel (SimpleGraph.cliqueSum g₁ g₂) B) (w_apex : W)
    (hcov : ∀ w', H.Adj w_apex w' → ∃ i : Fin 3, amalgInl g₁ g₂ (g₁ i) ∈ B w')
    (hrest : ∀ w ≠ w_apex, (B w ∩ Set.range (amalgInl g₁ g₂)).Nonempty) :
    IsMinor H (addCliqueAndApex H₁ (g₁ 0) (g₁ 1) (g₁ 2)) := by
  classical
  let SubH := H.induce {w | w ≠ w_apex}
  have hSubB : SubH.IsMinorModel (SimpleGraph.cliqueSum g₁ g₂) (fun w ↦ B w.1) :=
    ⟨fun w ↦ hB.nonempty w.1, fun w ↦ hB.connected w.1,
     fun w₁ w₂ hne ↦ hB.disjoint (fun h ↦ hne (Subtype.ext h)),
     fun _ _ hadj ↦ hB.exists_adj hadj⟩
  have hSubM := isMinorModel_left_of_cliqueSum hSubB (fun w ↦ hrest w.1 w.2)
  let B' : W → Set (Option V₁) := fun w ↦
    if w = w_apex then {none} else some '' {x : V₁ | amalgInl g₁ g₂ x ∈ B w}
  refine ⟨B', ⟨?_, ?_, ?_, ?_⟩⟩
  · intro w
    by_cases hw : w = w_apex
    · simp [B', hw]
    · simp only [B', eq_false hw, ↓reduceIte]
      exact (hSubM.nonempty ⟨w, hw⟩).image some
  · intro w
    by_cases hw : w = w_apex
    · have hBw : B' w = {none} := by simp [B', hw]
      rw [hBw]
      have : Nonempty ({none} : Set (Option V₁)) := ⟨⟨none, rfl⟩⟩
      refine SimpleGraph.Connected.mk ?_
      rintro ⟨x, hx⟩ ⟨y, hy⟩
      have hEq : x = y := (Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm
      subst hEq; exact SimpleGraph.Reachable.refl _
    · have hBw : B' w = some '' {x : V₁ | amalgInl g₁ g₂ x ∈ B w} := by simp [B', hw]
      rw [hBw]
      have hc := hSubM.connected ⟨w, hw⟩
      have : Nonempty (some '' {x : V₁ | amalgInl g₁ g₂ x ∈ B w} : Set (Option V₁)) :=
        ⟨⟨some (hSubM.nonempty ⟨w, hw⟩).choose, ⟨_, (hSubM.nonempty ⟨w, hw⟩).choose_spec, rfl⟩⟩⟩
      refine SimpleGraph.Connected.mk ?_
      rintro ⟨_, ⟨x, hx, rfl⟩⟩ ⟨_, ⟨y, hy, rfl⟩⟩
      obtain ⟨p⟩ := hc.preconnected ⟨x, hx⟩ ⟨y, hy⟩
      have hlift : ∀ {u v : {x : V₁ | amalgInl g₁ g₂ x ∈ B w}}
          (q : (H₁.induce {x : V₁ | amalgInl g₁ g₂ x ∈ B w}).Walk u v),
          ((addCliqueAndApex H₁ (g₁ 0) (g₁ 1) (g₁ 2)).induce
            (some '' {x : V₁ | amalgInl g₁ g₂ x ∈ B w})).Reachable
            ⟨some u.1, ⟨u.1, u.2, rfl⟩⟩ ⟨some v.1, ⟨v.1, v.2, rfl⟩⟩ := by
        intro u v q
        induction q with
        | nil => exact SimpleGraph.Reachable.refl _
        | @cons a b c hab _ ih =>
          have hstep : ((addCliqueAndApex H₁ (g₁ 0) (g₁ 1) (g₁ 2)).induce
              (some '' {x : V₁ | amalgInl g₁ g₂ x ∈ B w})).Adj
              ⟨some a.1, ⟨a.1, a.2, rfl⟩⟩ ⟨some b.1, ⟨b.1, b.2, rfl⟩⟩ :=
            ⟨fun h ↦ hab.ne (Subtype.ext h), Or.inl hab⟩
          exact hstep.reachable.trans ih
      exact hlift p
  · intro w₁ w₂ hne
    rw [Set.disjoint_left]
    intro z hz1 hz2
    by_cases h1 : w₁ = w_apex <;> by_cases h2 : w₂ = w_apex
    · exact hne (h1.trans h2.symm)
    · simp only [B', eq_true h1, eq_false h2, ↓reduceIte, Set.mem_singleton_iff,
        Set.mem_image] at hz1 hz2
      obtain ⟨x, _, hx⟩ := hz2
      rw [hz1] at hx; cases hx
    · simp only [B', eq_false h1, eq_true h2, ↓reduceIte, Set.mem_singleton_iff,
        Set.mem_image] at hz1 hz2
      obtain ⟨x, _, hx⟩ := hz1
      rw [hz2] at hx; cases hx
    · simp only [B', eq_false h1, eq_false h2, ↓reduceIte, Set.mem_image] at hz1 hz2
      obtain ⟨x, hx, rfl⟩ := hz1
      obtain ⟨y, hy, hyx⟩ := hz2
      have hxy : y = x := Option.some.inj hyx
      exact Set.disjoint_left.mp (hSubM.disjoint (show (⟨w₁, h1⟩ : {w | w ≠ w_apex}) ≠ ⟨w₂, h2⟩
        from fun h ↦ hne (congrArg Subtype.val h))) hx (hxy ▸ hy)
  · intro u v huv
    by_cases hu : u = w_apex
    · subst u
      have hv : v ≠ w_apex := huv.ne.symm
      obtain ⟨i, hi⟩ := hcov v huv
      refine ⟨none, by simp only [B', ↓reduceIte]; rfl, some (g₁ i), ?_, ?_⟩
      · show some (g₁ i) ∈ B' v
        simp only [B', eq_false hv, ↓reduceIte]
        exact ⟨g₁ i, hi, rfl⟩
      · fin_cases i <;> simp [addCliqueAndApex_adj_none_some]
    · by_cases hv : v = w_apex
      · subst v
        obtain ⟨i, hi⟩ := hcov u huv.symm
        refine ⟨some (g₁ i), ?_, none, by simp only [B', ↓reduceIte]; rfl, ?_⟩
        · show some (g₁ i) ∈ B' u
          simp only [B', eq_false hu, ↓reduceIte]
          exact ⟨g₁ i, hi, rfl⟩
        · fin_cases i <;> simp [addCliqueAndApex_adj_some_none]
      · obtain ⟨x, hx, y, hy, hxy⟩ := hSubM.exists_adj (show SubH.Adj ⟨u, hu⟩ ⟨v, hv⟩ from huv)
        refine ⟨some x, ?_, some y, ?_, ⟨hxy.ne, Or.inl hxy⟩⟩
        · show some x ∈ B' u
          simp only [B', eq_false hu, ↓reduceIte]
          exact ⟨x, hx, rfl⟩
        · show some y ∈ B' v
          simp only [B', eq_false hv, ↓reduceIte]
          exact ⟨y, hy, rfl⟩

/-- **`lem:par_mim_net_correct` Part 2 (`main.tex:826-830`)**: if `H₁` and `H₂` are Wagner-planar
graphs whose shared 3-clique lies on a common face of each (i.e., `addCliqueAndApex` is
Wagner-planar for both), then their 3-clique-sum `SimpleGraph.cliqueSum g₁ g₂` is Wagner-planar. -/
theorem isWagnerPlanar_cliqueSum_of_apex {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (g₁ : Copy (completeGraph (Fin 3)) H₁) (g₂ : Copy (completeGraph (Fin 3)) H₂)
    (h₁ : (addCliqueAndApex H₁ (g₁ 0) (g₁ 1) (g₁ 2)).IsWagnerPlanar)
    (h₂ : (addCliqueAndApex H₂ (g₂ 0) (g₂ 1) (g₂ 2)).IsWagnerPlanar) :
    (SimpleGraph.cliqueSum g₁ g₂).IsWagnerPlanar := by
  have hH1 : H₁.IsWagnerPlanar := h₁.of_isMinor
    (SimpleGraph.Copy.isMinor
      ⟨{ toFun := some, map_rel' := fun hadj ↦ ⟨hadj.ne, Or.inl hadj⟩ }, Option.some_injective V₁⟩)
  have hH2 : H₂.IsWagnerPlanar := h₂.of_isMinor
    (SimpleGraph.Copy.isMinor
      ⟨{ toFun := some, map_rel' := fun hadj ↦ ⟨hadj.ne, Or.inl hadj⟩ }, Option.some_injective V₂⟩)
  rw [SimpleGraph.isWagnerPlanar_iff]
  constructor
  · rintro ⟨B, hB⟩
    by_cases hL : ∀ w : Fin 5, (B w ∩ Set.range (amalgInl g₁ g₂)).Nonempty
    · exact hH1.not_isMinor_completeGraph_fin5 ⟨_, isMinorModel_left_of_cliqueSum hB hL⟩
    · by_cases hR : ∀ w : Fin 5, (B w ∩ Set.range (amalgInr g₁ g₂)).Nonempty
      · exact hH2.not_isMinor_completeGraph_fin5 ⟨_, isMinorModel_right_of_cliqueSum hB hR⟩
      · push Not at hL hR
        obtain ⟨w₁, hw1⟩ := hL
        obtain ⟨w₂, hw2⟩ := hR
        have hne12 : w₁ ≠ w₂ := by
          rintro rfl
          obtain ⟨z, hz⟩ := hB.nonempty w₁
          rcases SimpleGraph.exists_amalgInl_or_amalgInr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
          · exact (Set.eq_empty_iff_forall_notMem.mp hw1) _ ⟨hz, x, rfl⟩
          · exact (Set.eq_empty_iff_forall_notMem.mp hw2) _ ⟨hz, y, rfl⟩
        obtain ⟨a, ha, b, hb, hab⟩ := hB.exists_adj hne12
        rw [SimpleGraph.hSum_adj_iff] at hab
        rcases hab with ⟨x, _, _, rfl, _⟩ | ⟨_, y, _, _, rfl⟩
        · exact (Set.eq_empty_iff_forall_notMem.mp hw1) _ ⟨ha, x, rfl⟩
        · exact (Set.eq_empty_iff_forall_notMem.mp hw2) _ ⟨hb, y, rfl⟩
  · rintro ⟨B, hB⟩
    by_cases hL : ∀ w : Fin 3 ⊕ Fin 3, (B w ∩ Set.range (amalgInl g₁ g₂)).Nonempty
    · exact hH1.not_isMinor_completeBipartiteGraph_fin3 ⟨_, isMinorModel_left_of_cliqueSum hB hL⟩
    · by_cases hR : ∀ w : Fin 3 ⊕ Fin 3, (B w ∩ Set.range (amalgInr g₁ g₂)).Nonempty
      · exact hH2.not_isMinor_completeBipartiteGraph_fin3 ⟨_, isMinorModel_right_of_cliqueSum hB hR⟩
      · push Not at hL hR
        obtain ⟨w₁, hw1⟩ := hL
        obtain ⟨w₂, hw2⟩ := hR
        have hno_cross : ∀ u v : Fin 3 ⊕ Fin 3,
            B u ∩ Set.range (amalgInl g₁ g₂) = ∅ →
            B v ∩ Set.range (amalgInr g₁ g₂) = ∅ →
            ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).Adj u v := by
          intro u v hu hv hadj
          obtain ⟨a, ha, b, hb, hab⟩ := hB.exists_adj hadj
          rw [SimpleGraph.hSum_adj_iff] at hab
          rcases hab with ⟨x, _, _, rfl, _⟩ | ⟨_, y, _, _, rfl⟩
          · exact (Set.eq_empty_iff_forall_notMem.mp hu) _ ⟨ha, x, rfl⟩
          · exact (Set.eq_empty_iff_forall_notMem.mp hv) _ ⟨hb, y, rfl⟩
        have hhit_S : ∀ v : Fin 3 ⊕ Fin 3,
            (completeBipartiteGraph (Fin 3) (Fin 3)).Adj w₁ v →
            (completeBipartiteGraph (Fin 3) (Fin 3)).Adj w₂ v →
            ∃ i : Fin 3, amalgInl g₁ g₂ (g₁ i) ∈ B v := by
          intro v hv1 hv2
          obtain ⟨a, ha, b, hb, hab⟩ := hB.exists_adj hv1
          obtain ⟨c, hc, d, hd, hcd⟩ := hB.exists_adj hv2
          have hbR : ∃ r : V₂, amalgInr g₁ g₂ r = b := by
            rw [SimpleGraph.hSum_adj_iff] at hab
            rcases hab with ⟨x, _, _, rfl, _⟩ | ⟨_, y, _, _, rfl⟩
            · exfalso; exact (Set.eq_empty_iff_forall_notMem.mp hw1) _ ⟨ha, x, rfl⟩
            · exact ⟨y, rfl⟩
          have hdL : ∃ l : V₁, amalgInl g₁ g₂ l = d := by
            rw [SimpleGraph.hSum_adj_iff] at hcd
            rcases hcd with ⟨_, y, _, _, rfl⟩ | ⟨x, _, _, rfl, _⟩
            · exact ⟨y, rfl⟩
            · exfalso; exact (Set.eq_empty_iff_forall_notMem.mp hw2) _ ⟨hc, x, rfl⟩
          obtain ⟨r, rfl⟩ := hbR
          obtain ⟨l, rfl⟩ := hdL
          by_cases hbase : ∃ x₁ : V₁, amalgInl g₁ g₂ x₁ = amalgInr g₁ g₂ r
          · obtain ⟨x₁, hx1⟩ := hbase
            obtain ⟨i, hi, _⟩ :=
              (SimpleGraph.amalgInl_eq_amalgInr_iff g₁.injective g₂.injective).mp hx1
            refine ⟨i, ?_⟩
            have hi' : g₁ i = x₁ := hi
            rw [hi', hx1]; exact hb
          · obtain ⟨p⟩ :=
              (hB.connected v).preconnected ⟨amalgInr g₁ g₂ r, hb⟩ ⟨amalgInl g₁ g₂ l, hd⟩
            have hwalk : ∀ {z e : B v}
                (q : ((SimpleGraph.cliqueSum g₁ g₂).induce (B v)).Walk z e),
                e.1 = amalgInl g₁ g₂ l →
                (¬ ∃ x₁, amalgInl g₁ g₂ x₁ = z.1) → ∃ i : Fin 3, amalgInl g₁ g₂ (g₁ i) ∈ B v := by
              intro z e q
              induction q with
              | nil => intro he hz; exact absurd ⟨l, he.symm⟩ hz
              | @cons z z' _ hzz' rest ih =>
                intro he hz
                by_cases hz' : ∃ x', amalgInl g₁ g₂ x' = z'.1
                · obtain ⟨x', hx'⟩ := hz'
                  have h1 : (SimpleGraph.cliqueSum g₁ g₂).Adj z.1 z'.1 := hzz'
                  rw [SimpleGraph.hSum_adj_iff] at h1
                  rcases h1 with ⟨p, _, _, hp, _⟩ | ⟨_, q, _, _, hq⟩
                  · exact absurd ⟨p, hp⟩ hz
                  · rw [← hx'] at hq
                    obtain ⟨i, hi, _⟩ :=
                      (SimpleGraph.amalgInl_eq_amalgInr_iff g₁.injective g₂.injective).mp hq.symm
                    refine ⟨i, ?_⟩
                    have hi' : g₁ i = x' := hi
                    rw [hi', hx']; exact z'.2
                · exact ih he hz'
            exact hwalk p rfl hbase
        -- Every vertex `w` meets `range amalgInl` or `range amalgInr`.
        have hmeet_any : ∀ w : Fin 3 ⊕ Fin 3,
            (B w ∩ Set.range (amalgInl g₁ g₂)).Nonempty ∨
            (B w ∩ Set.range (amalgInr g₁ g₂)).Nonempty := fun w ↦ by
          obtain ⟨z, hz⟩ := hB.nonempty w
          rcases SimpleGraph.exists_amalgInl_or_amalgInr z with ⟨x, rfl⟩ | ⟨y, rfl⟩
          · exact Or.inl ⟨amalgInl g₁ g₂ x, hz, x, rfl⟩
          · exact Or.inr ⟨amalgInr g₁ g₂ y, hz, y, rfl⟩
        have hw1_R : (B w₁ ∩ Set.range (amalgInr g₁ g₂)).Nonempty :=
          (hmeet_any w₁).resolve_left (by rw [hw1]; exact Set.not_nonempty_empty)
        have hw2_L : (B w₂ ∩ Set.range (amalgInl g₁ g₂)).Nonempty :=
          (hmeet_any w₂).resolve_right (by rw [hw2]; exact Set.not_nonempty_empty)
        have hne12 : w₁ ≠ w₂ := fun h ↦
          Set.not_nonempty_empty (hw1 ▸ h ▸ hw2_L)
        -- `w₁` and `w₂` must lie on the same side of `K_{3,3}`, so they share all 3 neighbors!
        have hsame_nbrs : ∀ v, (completeBipartiteGraph (Fin 3) (Fin 3)).Adj w₁ v ↔
            (completeBipartiteGraph (Fin 3) (Fin 3)).Adj w₂ v := by
          cases w₁ <;> cases w₂
          · intro v; cases v <;> simp
          · exfalso; exact hno_cross _ _ hw1 hw2 (Or.inl ⟨rfl, rfl⟩)
          · exfalso; exact hno_cross _ _ hw1 hw2 (Or.inr ⟨rfl, rfl⟩)
          · intro v; cases v <;> simp
        -- Moreover, there is a unique 3rd vertex `w₃` on the same side as `w₁, w₂`!
        have hex3 : ∃ w₃ : Fin 3 ⊕ Fin 3, w₃ ≠ w₁ ∧ w₃ ≠ w₂ ∧
            ∀ w : Fin 3 ⊕ Fin 3, w = w₁ ∨ w = w₂ ∨ w = w₃ ∨
              (completeBipartiteGraph (Fin 3) (Fin 3)).Adj w₁ w := by
          cases w₁ with
          | inl a₁ =>
            cases w₂ with
            | inr b₂ => exfalso; exact hno_cross _ _ hw1 hw2 (Or.inl ⟨rfl, rfl⟩)
            | inl a₂ =>
              have hne_a : a₁ ≠ a₂ := fun h ↦ hne12 (congrArg Sum.inl h)
              refine ⟨Sum.inl (thirdFin3 a₁ a₂), fun h ↦ (thirdFin3_ne hne_a).1 (Sum.inl.inj h),
                fun h ↦ (thirdFin3_ne hne_a).2 (Sum.inl.inj h), ?_⟩
              rintro (a | b)
              · rcases fin3_cases_of_ne hne_a a with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          | inr b₁ =>
            cases w₂ with
            | inl a₂ => exfalso; exact hno_cross _ _ hw1 hw2 (Or.inr ⟨rfl, rfl⟩)
            | inr b₂ =>
              have hne_b : b₁ ≠ b₂ := fun h ↦ hne12 (congrArg Sum.inr h)
              refine ⟨Sum.inr (thirdFin3 b₁ b₂), fun h ↦ (thirdFin3_ne hne_b).1 (Sum.inr.inj h),
                fun h ↦ (thirdFin3_ne hne_b).2 (Sum.inr.inj h), ?_⟩
              rintro (a | b)
              · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
              · rcases fin3_cases_of_ne hne_b b with rfl | rfl | rfl
                · exact Or.inl rfl
                · exact Or.inr (Or.inl rfl)
                · exact Or.inr (Or.inr (Or.inl rfl))
        obtain ⟨w₃, _, _, hpart⟩ := hex3
        -- Either `w₃` meets `range amalgInl` (contradicting `h₁` via `w₁`), or `range amalgInr`
        -- (contradicting `h₂` via `w₂` + `cliqueSumSwapIso`)!
        rcases hmeet_any w₃ with hw3_L | hw3_R
        · refine h₁.not_isMinor_completeBipartiteGraph_fin3
            (isMinor_apex_left_of_cliqueSum hB w₁
              (fun v hv ↦ hhit_S v hv ((hsame_nbrs v).mp hv)) ?_)
          intro w hwne
          rcases hpart w with rfl | rfl | rfl | hadj
          · exact absurd rfl hwne
          · exact hw2_L
          · exact hw3_L
          · obtain ⟨i, hi⟩ := hhit_S w hadj ((hsame_nbrs w).mp hadj)
            exact ⟨amalgInl g₁ g₂ (g₁ i), hi, g₁ i, rfl⟩
        · let swap := cliqueSumSwapIso g₁ g₂
          have hBswap : (completeBipartiteGraph (Fin 3) (Fin 3)).IsMinorModel
              (SimpleGraph.cliqueSum g₂ g₁) (fun w ↦ swap '' B w) := by
            refine ⟨fun w ↦ (hB.nonempty w).image swap, fun w ↦ ?_, ?_, ?_⟩
            · let e : ((SimpleGraph.cliqueSum g₁ g₂).induce (B w)) ≃g
                  ((SimpleGraph.cliqueSum g₂ g₁).induce (swap '' B w)) :=
                { toFun := fun x ↦ ⟨swap x.1, ⟨x.1, x.2, rfl⟩⟩
                  invFun := fun y ↦ ⟨swap.symm y.1, by
                    obtain ⟨z, hz, hy⟩ := y.2; simpa [← hy] using hz⟩
                  left_inv := fun x ↦ Subtype.ext (swap.symm_apply_apply x.1)
                  right_inv := fun y ↦ Subtype.ext (swap.apply_symm_apply y.1)
                  map_rel_iff' := fun {x y} ↦ swap.map_rel_iff }
              exact (e.connected_iff).mp (hB.connected w)
            · intro u v hne
              rw [Set.disjoint_left]
              rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
              exact Set.disjoint_left.mp (hB.disjoint hne) hx (swap.injective hxy ▸ hy)
            · intro u v huv
              obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj huv
              exact ⟨swap x, ⟨x, hx, rfl⟩, swap y, ⟨y, hy, rfl⟩, swap.map_rel_iff.mpr hxy⟩
          refine h₂.not_isMinor_completeBipartiteGraph_fin3
            (isMinor_apex_left_of_cliqueSum hBswap w₂ ?_ ?_)
          · intro v hv
            obtain ⟨i, hi⟩ := hhit_S v ((hsame_nbrs v).mpr hv) hv
            refine ⟨i, ⟨amalgInl g₁ g₂ (g₁ i), hi, ?_⟩⟩
            have h1 : swap (amalgInl g₁ g₂ (g₁ i)) = amalgInr g₂ g₁ (g₁ i) :=
              cliqueSumSwapFun_amalgInl g₁ g₂ (g₁ i)
            exact h1.trans (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr g₂ g₁ i).symm
          · intro w hwne
            have hliftR : ∀ {u}, (B u ∩ Set.range (amalgInr g₁ g₂)).Nonempty →
                ((swap '' B u) ∩ Set.range (amalgInl g₂ g₁)).Nonempty := by
              rintro u ⟨_, hmem, y, rfl⟩
              exact ⟨amalgInl g₂ g₁ y,
                ⟨amalgInr g₁ g₂ y, hmem, cliqueSumSwapFun_amalgInr g₁ g₂ y⟩, y, rfl⟩
            rcases hpart w with rfl | rfl | rfl | hadj
            · exact hliftR hw1_R
            · exact absurd rfl hwne
            · exact hliftR hw3_R
            · obtain ⟨i, hi⟩ := hhit_S w hadj ((hsame_nbrs w).mp hadj)
              refine hliftR ⟨amalgInl g₁ g₂ (g₁ i), hi, g₂ i,
                (SimpleGraph.amalgInl_apply_f₁_eq_amalgInr g₁ g₂ i).symm⟩

/-- **`lem:par_mim_net_correct` Part 3 (`main.tex:831-838`)**: directed amalgamation along a clique
preserves treewidth upper bounds via `SimpleGraph.HasTreewidthLe.cliqueSum`. -/
theorem hasTreewidthLe_dirAmalg {U : Type*} [Finite U] {G₁ : Digraph V₁} {G₂ : Digraph V₂}
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (hH₁ : underlyingGraph G₁ ≤ H₁) (hH₂ : underlyingGraph G₂ ≤ H₂)
    (g₁ : Copy (completeGraph U) H₁) (g₂ : Copy (completeGraph U) H₂)
    {k : ℕ} (htw₁ : H₁.HasTreewidthLe k) (htw₂ : H₂.HasTreewidthLe k) :
    (underlyingGraph (dirAmalg G₁ G₂ g₁ g₂)).HasTreewidthLe k :=
  SimpleGraph.HasTreewidthLe.anti
    (underlyingGraph_dirAmalg_le_cliqueSum hH₁ hH₂ g₁ g₂) (htw₁.cliqueSum htw₂ g₁ g₂)

/-- Exact treewidth formula for clique-sums (`SimpleGraph.treewidth_cliqueSum`). -/
theorem treewidth_cliqueSum_eq {U : Type*} [Finite U] [Finite V₁] [Finite V₂]
    {H₁ : SimpleGraph V₁} {H₂ : SimpleGraph V₂}
    (g₁ : Copy (completeGraph U) H₁) (g₂ : Copy (completeGraph U) H₂) :
    (SimpleGraph.cliqueSum g₁ g₂).treewidth = max H₁.treewidth H₂.treewidth :=
  SimpleGraph.treewidth_cliqueSum g₁ g₂

end CliqueSumPlanarity

end Papers.arxiv_2407_00237
