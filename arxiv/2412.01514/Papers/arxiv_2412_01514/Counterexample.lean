module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Hamann, Karl Heuer, "An End Degree
   for Digraphs", arXiv:2412.01514, https://arxiv.org/abs/2412.01514, DOI:
   https://doi.org/10.1002/jgt.70084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Ends

import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Counterexample for Joint Ray and Anti-Ray Ubiquity and Double-Ray Glueing

Formalization of Section 4 (`\label{sec:ex}`) of Matthias Hamann and Karl Heuer,
"An end degree for digraphs" (`arXiv:2412.01514v2`, `End-degree_arx_v2.tex`, lines 354–624):

1. **Counterexample digraph (`counterexampleDigraph`, `\label{thm:InfRaysInfAntiRays}`)**:
   Using zero-indexed coordinates `(a, b) : ℕ × ℕ` with `a * (a + 1) / 2 ≤ b` (corresponding to
   one-indexed vertices `x^{a+1}_{b+1}`), `counterexampleDigraph` consists of:
   - vertical ray arcs `(a, b) → (a, b + 1)` along each ray `R_{a+1}`,
   - horizontal backward arcs `(a + 1, b) → (a, b)` for `(a + 1) * (a + 2) / 2 ≤ b`, and
   - diagonal arcs `(0, (m + 1) * (m + 2) / 2 + r) → (m, m * (m + 1) / 2 + r)` for `m ≥ 1` and
     `r < m + 1`.
2. **Infinitely many disjoint rays, anti-rays, and mandatory intersections
   (`thm_infRaysInfAntiRays`)**:
   - `(i)` The vertical rays `verticalRay i` (`i : ℕ`) are pairwise vertex-disjoint.
   - `(ii)` The zig-zag anti-rays `diagonalAntiRay s` (`s : ℕ`) are pairwise vertex-disjoint.
   - `(iii)` Every ray and every anti-ray in `counterexampleDigraph` share a vertex, proved via
     finite barrier sets determined by diagonal jumps along column `0`.
3. **Joint ubiquity problem and double-ray glueing (`JointRaysAntiRaysUbiquityProblem`,
   `DoubleRayUbiquityProblem`, `prop_rays_anti_eq_double`)**:
   - `\label{prob:ubiquity:rays+anti}`: `JointRaysAntiRaysUbiquityProblem`.
   - `\label{prob:GKR1.3}`: `DoubleRayUbiquityProblem`
     (`Digraph.GutKrillReichDoubleRayUbiquityConjecture`).
   - `\label{prop:rays+anti=double}`: `prop_rays_anti_eq_double`, constructing `n` pairwise
     vertex-disjoint double rays whose forward and backward tails lie in `ω` from `n` pairwise
     vertex-disjoint rays and `n` pairwise vertex-disjoint anti-rays in `ω` via infinite set-to-set
     Menger duality (`Digraph.exists_disjoint_abDipaths_iff_forall_le_encard_separator`), together
     with the conditional consequences of `DoubleRayUbiquityProblem`.
-/

@[expose] public section

open Finset Function Relation Set

namespace Papers.arxiv_2412_01514

open Digraph

/-! ### 1. Triangular Numbers and the Counterexample Digraph -/

section CounterexampleDef

/-- The `n`-th triangular number `n * (n + 1) / 2 = ∑_{j=1}^n j`. -/
def tri (n : ℕ) : ℕ := n * (n + 1) / 2

@[simp] lemma tri_zero : tri 0 = 0 := rfl

lemma two_mul_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  dsimp [tri]
  omega

lemma tri_succ (n : ℕ) : tri (n + 1) = tri n + (n + 1) := by
  have h1 := two_mul_tri n
  have h2 := two_mul_tri (n + 1)
  have h3 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
  omega

lemma le_tri (n : ℕ) : n ≤ tri n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => rw [tri_succ]; omega

lemma tri_mono : Monotone tri := by
  intro a b hab
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [← Nat.add_assoc, tri_succ]
    exact (ih (Nat.le_add_right a d)).trans (Nat.le_add_right _ _)

lemma tri_lt_tri_of_lt {a b : ℕ} (hab : a < b) : tri a < tri b := by
  have h1 : tri (a + 1) ≤ tri b := tri_mono hab
  rw [tri_succ] at h1
  omega

lemma tri_add_lt_tri_succ {m r : ℕ} (hr : r < m + 1) : tri m + r < tri (m + 1) := by
  rw [tri_succ]; omega

lemma tri_block_unique {m₁ r₁ m₂ r₂ : ℕ} (hr₁ : r₁ < m₁ + 1) (hr₂ : r₂ < m₂ + 1)
    (heq : tri m₁ + r₁ = tri m₂ + r₂) : m₁ = m₂ ∧ r₁ = r₂ := by
  have hm : m₁ = m₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := tri_add_lt_tri_succ hr₁
      have h2 : tri (m₁ + 1) ≤ tri m₂ := tri_mono hlt
      omega
    · have h1 := tri_add_lt_tri_succ hr₂
      have h2 : tri (m₂ + 1) ≤ tri m₁ := tri_mono hgt
      omega
  subst hm
  exact ⟨rfl, by omega⟩

/-- Vertices of the counterexample digraph: zero-indexed pairs `(a, b)` with `tri a ≤ b`,
corresponding to `x^{a+1}_{b+1}` in one-indexed notation. -/
abbrev CounterexampleVertex : Type := {p : ℕ × ℕ // tri p.1 ≤ p.2}

/-- Construct a `CounterexampleVertex` from coordinates `(a, b)` with `tri a ≤ b`. -/
def mkVert (a b : ℕ) (h : tri a ≤ b) : CounterexampleVertex := ⟨(a, b), h⟩

@[simp] lemma mkVert_fst (a b : ℕ) (h : tri a ≤ b) : (mkVert a b h).1.1 = a := rfl
@[simp] lemma mkVert_snd (a b : ℕ) (h : tri a ≤ b) : (mkVert a b h).1.2 = b := rfl

lemma mkVert_inj {a₁ b₁ a₂ b₂ : ℕ} {h₁ : tri a₁ ≤ b₁} {h₂ : tri a₂ ≤ b₂}
    (heq : mkVert a₁ b₁ h₁ = mkVert a₂ b₂ h₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have h := congrArg Subtype.val heq
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

/-- Arc relation of the counterexample digraph:
1. Vertical ray arcs `(a, b) → (a, b + 1)`.
2. Horizontal backward arcs `(a + 1, b) → (a, b)`.
3. Diagonal arcs `(0, tri (m + 1) + r) → (m, tri m + r)` for `1 ≤ m` and `r < m + 1`. -/
def counterexampleAdj (u v : CounterexampleVertex) : Prop :=
  (v.1.1 = u.1.1 ∧ v.1.2 = u.1.2 + 1) ∨
  (u.1.1 = v.1.1 + 1 ∧ v.1.2 = u.1.2) ∨
  (u.1.1 = 0 ∧ 1 ≤ v.1.1 ∧ ∃ r < v.1.1 + 1,
    u.1.2 = tri (v.1.1 + 1) + r ∧ v.1.2 = tri v.1.1 + r)

/-- The planar counterexample digraph from Section 4 (`\label{thm:InfRaysInfAntiRays}`). -/
def counterexampleDigraph : Digraph CounterexampleVertex where
  Adj := counterexampleAdj

lemma adj_vertical (a b : ℕ) (h : tri a ≤ b) :
    counterexampleDigraph.Adj (mkVert a b h) (mkVert a (b + 1) (h.trans (Nat.le_succ b))) :=
  .inl ⟨rfl, rfl⟩

lemma adj_horizontal (a b : ℕ) (h : tri (a + 1) ≤ b) :
    counterexampleDigraph.Adj (mkVert (a + 1) b h)
      (mkVert a b ((tri_mono (Nat.le_succ a)).trans h)) :=
  .inr (.inl ⟨rfl, rfl⟩)

lemma adj_diagonal (m r : ℕ) (hm : 1 ≤ m) (hr : r < m + 1) :
    counterexampleDigraph.Adj
      (mkVert 0 (tri (m + 1) + r) (Nat.zero_le _))
      (mkVert m (tri m + r) (Nat.le_add_right _ _)) :=
  .inr (.inr ⟨rfl, hm, r, hr, rfl, rfl⟩)

end CounterexampleDef

/-! ### 2. Infinitely Many Pairwise Disjoint Rays (`thm:InfRaysInfAntiRays` (i)) -/

section DisjointRays

/-- The `i`-th vertical ray `(i, tri i + n)` (`n : ℕ`) in `counterexampleDigraph`. -/
def verticalRay (i : ℕ) : ParamRay counterexampleDigraph where
  toFun n := mkVert i (tri i + n) (Nat.le_add_right _ _)
  injective' m n h := by
    have h2 := (mkVert_inj h).2
    omega
  adj' n := adj_vertical i (tri i + n) (Nat.le_add_right _ _)

lemma verticalRay_pairwise_disjoint :
    Pairwise fun i j ↦
      (verticalRay i).toSubgraph.VertexDisjoint (verticalRay j).toSubgraph := by
  intro i j hij
  rw [Subgraph.vertexDisjoint_def, Set.disjoint_left]
  rintro _ ⟨m, rfl⟩ ⟨n, h⟩
  exact hij (mkVert_inj h).1.symm

end DisjointRays

/-! ### 3. Infinitely Many Pairwise Disjoint Anti-Rays (`thm:InfRaysInfAntiRays` (ii)) -/

section DisjointAntiRays

/-- Recursive position `(m, a)` (with `m ≥ m₀` and `a ≤ m`) along the `s`-th zig-zag anti-ray. -/
def antiRayPos (m₀ : ℕ) : ℕ → ℕ × ℕ
  | 0 => (m₀, 0)
  | n + 1 =>
    let p := antiRayPos m₀ n
    if p.2 < p.1 then (p.1, p.2 + 1) else (p.1 + 1, 0)

lemma antiRayPos_bounds (m₀ n : ℕ) :
    m₀ ≤ (antiRayPos m₀ n).1 ∧ (antiRayPos m₀ n).2 ≤ (antiRayPos m₀ n).1 := by
  induction n with
  | zero => exact ⟨le_rfl, Nat.zero_le _⟩
  | succ n ih =>
    dsimp [antiRayPos]
    split_ifs with hlt
    · exact ⟨ih.1, by omega⟩
    · exact ⟨by omega, Nat.zero_le _⟩

lemma antiRayPos_rank (m₀ n : ℕ) :
    tri (antiRayPos m₀ n).1 + (antiRayPos m₀ n).2 = tri m₀ + n := by
  induction n with
  | zero => simp [antiRayPos]
  | succ n ih =>
    have hb := (antiRayPos_bounds m₀ n).2
    dsimp [antiRayPos]
    split_ifs with hlt
    · dsimp only; omega
    · have heq : (antiRayPos m₀ n).2 = (antiRayPos m₀ n).1 := by omega
      dsimp only
      rw [tri_succ]
      omega

lemma antiRayPos_injective (m₀ : ℕ) : Function.Injective (antiRayPos m₀) := by
  intro n₁ n₂ heq
  have h1 := antiRayPos_rank m₀ n₁
  have h2 := antiRayPos_rank m₀ n₂
  rw [heq] at h1
  omega

/-- The `s`-th zig-zag anti-ray in `counterexampleDigraph`, traversing horizontal blocks
`(m, tri m + s) ← ... ← (0, tri m + s)` and jumping diagonally
`(0, tri (m + 1) + s) → (m, tri m + s)` for every `m ≥ max 1 s`. -/
def diagonalAntiRay (s : ℕ) : ParamAntiRay counterexampleDigraph where
  toFun n :=
    let p := antiRayPos (max 1 s) n
    mkVert p.2 (tri p.1 + s)
      ((tri_mono (antiRayPos_bounds (max 1 s) n).2).trans (Nat.le_add_right _ _))
  injective' n₁ n₂ heq := by
    have ⟨hfst, hsnd⟩ := mkVert_inj heq
    have hm₁ : max 1 s ≤ (antiRayPos (max 1 s) n₁).1 := (antiRayPos_bounds (max 1 s) n₁).1
    have hm₂ : max 1 s ≤ (antiRayPos (max 1 s) n₂).1 := (antiRayPos_bounds (max 1 s) n₂).1
    have hm_eq : (antiRayPos (max 1 s) n₁).1 = (antiRayPos (max 1 s) n₂).1 :=
      (tri_block_unique (by omega) (by omega) hsnd).1
    exact antiRayPos_injective (max 1 s) (Prod.ext hm_eq hfst)
  adj' n := by
    have hb := antiRayPos_bounds (max 1 s) n
    dsimp only [antiRayPos]
    split_ifs with hlt
    · exact adj_horizontal (antiRayPos (max 1 s) n).2 (tri (antiRayPos (max 1 s) n).1 + s)
        ((tri_mono (by omega)).trans (Nat.le_add_right _ _))
    · have heq : (antiRayPos (max 1 s) n).2 = (antiRayPos (max 1 s) n).1 := by omega
      have hdiag := adj_diagonal (antiRayPos (max 1 s) n).1 s (by omega) (by omega)
      convert hdiag using 2

lemma diagonalAntiRay_pairwise_disjoint :
    Pairwise fun s₁ s₂ ↦
      (diagonalAntiRay s₁).toSubgraph.VertexDisjoint (diagonalAntiRay s₂).toSubgraph := by
  intro s₁ s₂ hne
  rw [Subgraph.vertexDisjoint_def, Set.disjoint_left]
  rintro _ ⟨n₁, rfl⟩ ⟨n₂, heq⟩
  have hsnd := (mkVert_inj heq).2
  have hm₁ := (antiRayPos_bounds (max 1 s₁) n₁).1
  have hm₂ := (antiRayPos_bounds (max 1 s₂) n₂).1
  exact hne (tri_block_unique (by omega) (by omega) hsnd).2.symm

end DisjointAntiRays

/-! ### 4. Mandatory Intersection of Every Ray and Anti-Ray (`thm:InfRaysInfAntiRays` (iii)) -/

section RayAntiRayIntersection

private lemma antiRay_reaches_col_zero (p : ParamAntiRay counterexampleDigraph) :
    ∀ t₀ : ℕ, ∃ t ≥ t₀, (p t).1.1 = 0 := by
  suffices h : ∀ k t₀ : ℕ, 2 * (p t₀).1.2 - (p t₀).1.1 ≤ k → ∃ t ≥ t₀, (p t).1.1 = 0 by
    intro t₀
    exact h (2 * (p t₀).1.2 - (p t₀).1.1) t₀ le_rfl
  intro k
  induction k with
  | zero =>
    intro t₀ hk
    have ha : (p t₀).1.1 ≤ (p t₀).1.2 := (le_tri _).trans (p t₀).2
    exact ⟨t₀, le_rfl, by omega⟩
  | succ k ih =>
    intro t₀ hk
    by_cases ha0 : (p t₀).1.1 = 0
    · exact ⟨t₀, le_rfl, ha0⟩
    · have ha1 : (p t₀).1.1 ≤ (p t₀).1.2 := (le_tri _).trans (p t₀).2
      rcases p.adj' t₀ with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, _, _⟩
      · obtain ⟨t, ht, h0⟩ := ih (t₀ + 1) (by omega)
        exact ⟨t, by omega, h0⟩
      · have ha2 : (p (t₀ + 1)).1.1 ≤ (p (t₀ + 1)).1.2 := (le_tri _).trans (p (t₀ + 1)).2
        obtain ⟨t, ht, h0⟩ := ih (t₀ + 1) (by omega)
        exact ⟨t, by omega, h0⟩
      · exact ⟨t₀ + 1, by omega, h1⟩

private lemma antiRay_visits_col_infinitely (p : ParamAntiRay counterexampleDigraph) :
    ∀ a t₀ : ℕ, ∃ t ≥ t₀, (p t).1.1 = a := by
  intro a
  induction a with
  | zero => exact antiRay_reaches_col_zero p
  | succ a ih =>
    intro t₀
    let f : ℕ → ℕ := Nat.rec (Classical.choose (ih t₀)) fun _ prev ↦
      Classical.choose (ih (prev + 1))
    have hf_ge0 : t₀ ≤ f 0 := (Classical.choose_spec (ih t₀)).1
    have hf_step : ∀ n, f n < f (n + 1) := fun n ↦
      Nat.lt_of_succ_le (Classical.choose_spec (ih (f n + 1))).1
    have hf_mono : StrictMono f := strictMono_nat_of_lt_succ hf_step
    have hf_col : ∀ n, (p (f n)).1.1 = a := by
      intro n
      cases n with
      | zero => exact (Classical.choose_spec (ih t₀)).2
      | succ n => exact (Classical.choose_spec (ih (f n + 1))).2
    have hex_high : ∀ t₁ : ℕ, ∃ t ≥ t₁, (p t).1.1 = a ∧ tri (a + 1) ≤ (p t).1.2 := by
      intro t₁
      by_contra hno
      push Not at hno
      let g : ℕ → ℕ := Nat.rec (Classical.choose (ih t₁)) fun _ prev ↦
        Classical.choose (ih (prev + 1))
      have hg_ge : t₁ ≤ g 0 := (Classical.choose_spec (ih t₁)).1
      have hg_step : ∀ n, g n < g (n + 1) := fun n ↦
        Nat.lt_of_succ_le (Classical.choose_spec (ih (g n + 1))).1
      have hg_mono : StrictMono g := strictMono_nat_of_lt_succ hg_step
      have hg_col : ∀ n, (p (g n)).1.1 = a := by
        intro n
        cases n with
        | zero => exact (Classical.choose_spec (ih t₁)).2
        | succ n => exact (Classical.choose_spec (ih (g n + 1))).2
      let S : Set CounterexampleVertex :=
        ((Finset.range (tri (a + 1))).filterMap
          (fun b ↦ if h : tri a ≤ b then some (mkVert a b h) else none)
          (by
            intro b₁ b₂ v hv₁ hv₂
            split_ifs at hv₁ hv₂ with h₁ h₂
            · exact (mkVert_inj (Option.some.inj (hv₁.trans hv₂.symm))).2
            · nomatch hv₂
            · nomatch hv₁
            · nomatch hv₁) : Finset CounterexampleVertex)
      have hsub : Set.range (fun n ↦ p (g n)) ⊆ S := by
        rintro _ ⟨n, rfl⟩
        simp only [S, Finset.coe_filterMap, Set.mem_ofPred_eq, Finset.mem_range]
        refine ⟨(p (g n)).1.2,
          hno (g n) (hg_ge.trans (hg_mono.monotone (Nat.zero_le n))) (hg_col n), ?_⟩
        have htri : tri a ≤ (p (g n)).1.2 := hg_col n ▸ (p (g n)).2
        simp only [htri, ↓reduceDIte, Option.some.injEq]
        exact Subtype.ext (Prod.ext (hg_col n).symm rfl)
      exact (Set.infinite_range_of_injective (p.injective'.comp hg_mono.injective))
        ((Finset.finite_toSet _).subset hsub)
    by_contra hno_next
    push Not at hno_next
    have hhit_corner : ∀ t : ℕ, t₀ ≤ t → (p t).1.1 = a → tri (a + 1) ≤ (p t).1.2 →
        ∃ u ≥ t, (p u).1.1 = a ∧ (p u).1.2 = tri (a + 1) := by
      intro t ht hat hbt
      have hwalk : ∀ k, k ≤ (p t).1.2 - tri (a + 1) →
          (p (t + k)).1.1 = a ∧ (p (t + k)).1.2 = (p t).1.2 - k := by
        intro k hk
        induction k with
        | zero => exact ⟨hat, rfl⟩
        | succ k ihk =>
          obtain ⟨hak, hbk⟩ := ihk (by omega)
          have hadj := p.adj' (t + k)
          have hidx : t + k + 1 = t + (k + 1) := by omega
          rw [hidx] at hadj
          rcases hadj with ⟨h1, h2⟩ | ⟨h1, _⟩ | ⟨_, _, r, hr, _, h2⟩
          · exact ⟨hak ▸ h1.symm, by omega⟩
          · exfalso; exact hno_next (t + (k + 1)) (by omega) (by omega)
          · have hlt := tri_add_lt_tri_succ hr
            rw [hak] at h2 hlt
            omega
      refine ⟨t + ((p t).1.2 - tri (a + 1)), by omega, ?_⟩
      have := hwalk ((p t).1.2 - tri (a + 1)) le_rfl
      exact ⟨this.1, by omega⟩
    obtain ⟨t₁, ht₁_ge, ha₁, hb₁⟩ := hex_high t₀
    obtain ⟨u₁, hu₁_ge, hau₁, hbu₁⟩ := hhit_corner t₁ ht₁_ge ha₁ hb₁
    obtain ⟨t₂, ht₂_ge, ha₂, hb₂⟩ := hex_high (u₁ + 1)
    obtain ⟨u₂, hu₂_ge, hau₂, hbu₂⟩ := hhit_corner t₂ (by omega) ha₂ hb₂
    have heq : p u₁ = p u₂ := Subtype.ext (Prod.ext (hau₁.trans hau₂.symm) (hbu₁.trans hbu₂.symm))
    have := p.injective' heq
    omega

private lemma antiRay_col_unbounded (p : ParamAntiRay counterexampleDigraph)
    (a B : ℕ) : ∃ t : ℕ, (p t).1.1 = a ∧ B ≤ (p t).1.2 := by
  by_contra hno
  push Not at hno
  let f : ℕ → ℕ := Nat.rec (Classical.choose (antiRay_visits_col_infinitely p a 0)) fun _ prev ↦
    Classical.choose (antiRay_visits_col_infinitely p a (prev + 1))
  have hf_step : ∀ n, f n < f (n + 1) := fun n ↦
    Nat.lt_of_succ_le (Classical.choose_spec (antiRay_visits_col_infinitely p a (f n + 1))).1
  have hf_mono : StrictMono f := strictMono_nat_of_lt_succ hf_step
  have hf_col : ∀ n, (p (f n)).1.1 = a := by
    intro n
    cases n with
    | zero => exact (Classical.choose_spec (antiRay_visits_col_infinitely p a 0)).2
    | succ n => exact (Classical.choose_spec (antiRay_visits_col_infinitely p a (f n + 1))).2
  let S : Set CounterexampleVertex :=
    ((Finset.range B).filterMap
      (fun b ↦ if h : tri a ≤ b then some (mkVert a b h) else none)
      (by
        intro b₁ b₂ v hv₁ hv₂
        split_ifs at hv₁ hv₂ with h₁ h₂
        · exact (mkVert_inj (Option.some.inj (hv₁.trans hv₂.symm))).2
        · nomatch hv₂
        · nomatch hv₁
        · nomatch hv₁) : Finset CounterexampleVertex)
  have hsub : Set.range (fun n ↦ p (f n)) ⊆ S := by
    rintro _ ⟨n, rfl⟩
    simp only [S, Finset.coe_filterMap, Set.mem_ofPred_eq, Finset.mem_range]
    refine ⟨(p (f n)).1.2, hno (f n) (hf_col n), ?_⟩
    have htri : tri a ≤ (p (f n)).1.2 := hf_col n ▸ (p (f n)).2
    simp only [htri, ↓reduceDIte, Option.some.injEq]
    exact Subtype.ext (Prod.ext (hf_col n).symm rfl)
  exact (Set.infinite_range_of_injective (p.injective'.comp hf_mono.injective))
    ((Finset.finite_toSet _).subset hsub)

private lemma ray_eventually_const_col_intersects
    (q : ParamRay counterexampleDigraph) (p : ParamAntiRay counterexampleDigraph)
    (T₀ a₀ : ℕ) (hconst : ∀ t ≥ T₀, (q t).1.1 = a₀) :
    ∃ n m : ℕ, q n = p m := by
  have hcol : ∀ k : ℕ, (q (T₀ + k)).1.1 = a₀ ∧ (q (T₀ + k)).1.2 = (q T₀).1.2 + k := by
    intro k
    induction k with
    | zero => exact ⟨hconst T₀ le_rfl, rfl⟩
    | succ k ih =>
      obtain ⟨ha1, hb1⟩ := ih
      have ha2 := hconst (T₀ + (k + 1)) (by omega)
      have hadj := q.adj' (T₀ + k)
      have hidx : T₀ + k + 1 = T₀ + (k + 1) := by omega
      rw [hidx] at hadj
      rcases hadj with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _, _⟩
      · exact ⟨ha2, by omega⟩
      · omega
      · omega
  obtain ⟨m, ham, hbm⟩ := antiRay_col_unbounded p a₀ (q T₀).1.2
  refine ⟨T₀ + ((p m).1.2 - (q T₀).1.2), m, Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact (hcol _).1.trans ham.symm
  · have := (hcol ((p m).1.2 - (q T₀).1.2)).2
    omega

private lemma ray_reaches_col_zero_of_not_const
    (q : ParamRay counterexampleDigraph)
    (hnc : ¬∃ T₀ a₀, ∀ t ≥ T₀, (q t).1.1 = a₀) :
    ∀ t₀ : ℕ, ∃ t ≥ t₀, (q t).1.1 = 0 := by
  suffices h : ∀ a t₀ : ℕ, (q t₀).1.1 = a → ∃ t ≥ t₀, (q t).1.1 = 0 by
    intro t₀; exact h (q t₀).1.1 t₀ rfl
  intro a
  induction a with
  | zero => intro t₀ ha; exact ⟨t₀, le_rfl, ha⟩
  | succ a ih =>
    intro t₀ ha
    have hex_ne : ∃ t ≥ t₀, (q t).1.1 ≠ a + 1 := by
      by_contra hall; push Not at hall; exact hnc ⟨t₀, a + 1, hall⟩
    classical
    let P_ne (d : ℕ) : Prop := (q (t₀ + d)).1.1 ≠ a + 1
    have hP_ne : ∃ d, P_ne d := by
      rcases hex_ne with ⟨t, ht, hne⟩
      refine ⟨t - t₀, ?_⟩
      dsimp [P_ne]
      rw [Nat.add_sub_of_le ht]
      exact hne
    let d₀ := Nat.find hP_ne
    have hd₀_ne : (q (t₀ + d₀)).1.1 ≠ a + 1 := Nat.find_spec hP_ne
    have hd₀_pos : 1 ≤ d₀ := by
      by_contra h0
      have : d₀ = 0 := by omega
      simp [this, ha] at hd₀_ne
    have hprev : (q (t₀ + (d₀ - 1))).1.1 = a + 1 := by
      by_contra hne
      exact Nat.find_min hP_ne (show d₀ - 1 < d₀ by omega) hne
    have hadj := q.adj' (t₀ + (d₀ - 1))
    have hidx : t₀ + (d₀ - 1) + 1 = t₀ + d₀ := by omega
    rw [hidx] at hadj
    rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _, _⟩
    · omega
    · obtain ⟨t, ht, h0⟩ := ih (t₀ + d₀) (by omega)
      exact ⟨t, by omega, h0⟩
    · omega

/-- Segment bounds and finite barrier region for a single diagonal excursion `q[t .. s]` of `q`
starting at `(0, tri (m + 1) + r)`, landing at `(m, tri m + r)` at `t + 1`, and returning to
column `0` at `(0, H)` at `s > t + 1`. -/
private structure JumpData (q : ParamRay counterexampleDigraph) where
  t : ℕ
  s : ℕ
  m : ℕ
  r : ℕ
  H : ℕ
  hts : t + 1 < s
  hm : 1 ≤ m
  hr : r < m + 1
  ht_col : (q t).1.1 = 0
  ht_val : (q t).1.2 = tri (m + 1) + r
  ht1_col : (q (t + 1)).1.1 = m
  ht1_val : (q (t + 1)).1.2 = tri m + r
  hs_col : (q s).1.1 = 0
  hs_val : (q s).1.2 = H
  hmid_pos : ∀ u, t + 1 ≤ u → u < s → 1 ≤ (q u).1.1
  hBH : tri (m + 1) + r < H

private noncomputable def JumpData.exitTime {q : ParamRay counterexampleDigraph}
    (J : JumpData q) (a : ℕ) : ℕ :=
  by
    classical
    exact if h : ∃ d, (q (J.t + 1 + d)).1.1 < a then
      J.t + 1 + Nat.find h
    else J.s

private lemma JumpData.exitTime_spec {q : ParamRay counterexampleDigraph} (J : JumpData q)
    {a : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ J.m) :
    J.t + 1 < J.exitTime a ∧ J.exitTime a ≤ J.s ∧
      (q (J.exitTime a)).1.1 = a - 1 ∧
      (q (J.exitTime a - 1)).1.1 = a ∧
      (q (J.exitTime a)).1.2 = (q (J.exitTime a - 1)).1.2 ∧
      ∀ u, J.t + 1 ≤ u → u < J.exitTime a → a ≤ (q u).1.1 := by
  classical
  have hts_le : J.t + 1 ≤ J.s := by have := J.hts; omega
  have hex : ∃ d, (q (J.t + 1 + d)).1.1 < a := by
    refine ⟨J.s - (J.t + 1), ?_⟩
    rw [Nat.add_sub_of_le hts_le, J.hs_col]
    omega
  have heq : J.exitTime a = J.t + 1 + Nat.find hex := by
    simp [JumpData.exitTime, hex]
  set d₀ := Nat.find hex
  have hd₀_lt : (q (J.t + 1 + d₀)).1.1 < a := Nat.find_spec hex
  have hd₀_le : d₀ ≤ J.s - (J.t + 1) := by
    refine Nat.find_min' hex ?_
    rw [Nat.add_sub_of_le hts_le, J.hs_col]
    omega
  have hd₀_pos : 1 ≤ d₀ := by
    by_contra h0
    have : d₀ = 0 := by omega
    simp [this, J.ht1_col] at hd₀_lt
    omega
  have hall_ge : ∀ u, J.t + 1 ≤ u → u < J.t + 1 + d₀ → a ≤ (q u).1.1 := by
    intro u hu1 hu2
    by_contra hlt
    have := Nat.find_min hex (show u - (J.t + 1) < d₀ by omega)
    rw [Nat.add_sub_of_le hu1] at this
    exact this (by omega)
  have hprev_ge : a ≤ (q (J.t + 1 + (d₀ - 1))).1.1 :=
    hall_ge _ (by omega) (by omega)
  have hadj := q.adj' (J.t + 1 + (d₀ - 1))
  have hidx : J.t + 1 + (d₀ - 1) + 1 = J.t + 1 + d₀ := by omega
  rw [hidx] at hadj
  have hpos_prev : 1 ≤ (q (J.t + 1 + (d₀ - 1))).1.1 := by omega
  have hidx2 : J.t + 1 + d₀ - 1 = J.t + 1 + (d₀ - 1) := by omega
  rw [heq, hidx2]
  rcases hadj with ⟨h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, _, _⟩
  · omega
  · refine ⟨by omega, by omega, by omega, by omega, h2, fun u hu1 hu2 ↦ hall_ge u hu1 hu2⟩
  · omega

private noncomputable def JumpData.high {q : ParamRay counterexampleDigraph}
    (J : JumpData q) (a : ℕ) : ℕ :=
  (q (J.exitTime a)).1.2

private noncomputable def JumpData.low {q : ParamRay counterexampleDigraph}
    (J : JumpData q) (a : ℕ) : ℕ :=
  if a < J.m then J.high (a + 1) else tri J.m + J.r

private lemma JumpData.high_one {q : ParamRay counterexampleDigraph} (J : JumpData q) :
    J.high 1 = J.H := by
  have ⟨h1, h2, _, _, _, _⟩ := J.exitTime_spec le_rfl J.hm
  have hs_eq : J.exitTime 1 = J.s := by
    by_contra hne
    have := J.hmid_pos (J.exitTime 1) (by omega) (by omega)
    omega
  simp [JumpData.high, hs_eq, J.hs_val]

private lemma JumpData.col_segment {q : ParamRay counterexampleDigraph} (J : JumpData q)
    {u₁ u₂ a : ℕ} (hu₁ : J.t + 1 ≤ u₁) (hu₂ : u₂ < J.exitTime a) (hle : u₁ ≤ u₂)
    (ha1 : 1 ≤ a) (ham : a ≤ J.m)
    (hstay : ∀ u, u₁ ≤ u → u ≤ u₂ → (q u).1.1 = a) :
    (q u₁).1.2 ≤ (q u₂).1.2 ∧
      ∀ y, (q u₁).1.2 ≤ y → y ≤ (q u₂).1.2 → ∃ u, u₁ ≤ u ∧ u ≤ u₂ ∧ (q u).1 = (a, y) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d with
  | zero =>
    simp only [Nat.add_zero]
    refine ⟨le_rfl, fun y hy1 hy2 ↦ ⟨u₁, le_rfl, le_rfl, ?_⟩⟩
    exact Prod.ext (hstay u₁ le_rfl le_rfl) (by omega)
  | succ d ih =>
    have hprev_ge : a ≤ (q (u₁ + d)).1.1 :=
      (J.exitTime_spec ha1 ham).2.2.2.2.2 (u₁ + d) (by omega) (by omega)
    have hcol_prev : (q (u₁ + d)).1.1 = a := hstay (u₁ + d) (Nat.le_add_right u₁ d) (by omega)
    have hcol_curr : (q (u₁ + (d + 1))).1.1 = a := hstay (u₁ + (d + 1)) (by omega) le_rfl
    have hadj := q.adj' (u₁ + d)
    have hidx : u₁ + d + 1 = u₁ + (d + 1) := by omega
    rw [hidx] at hadj
    rcases hadj with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _, _⟩
    · obtain ⟨hmono, hcov⟩ :=
        ih (by omega) (Nat.le_add_right u₁ d) fun u h1 h2 ↦ hstay u h1 (by omega)
      refine ⟨by omega, fun y hy1 hy2 ↦ ?_⟩
      by_cases hy_last : y = (q (u₁ + (d + 1))).1.2
      · exact ⟨u₁ + (d + 1), by omega, le_rfl, Prod.ext hcol_curr hy_last.symm⟩
      · obtain ⟨u, hu1, hu2, hqu⟩ := hcov y hy1 (by omega)
        exact ⟨u, hu1, by omega, hqu⟩
    · omega
    · omega

private lemma JumpData.segment_properties {q : ParamRay counterexampleDigraph} (J : JumpData q)
    {a : ℕ} (ha1 : 1 ≤ a) (ham : a ≤ J.m) :
    J.low a ≤ J.high a ∧
      ∀ y, J.low a ≤ y → y ≤ J.high a → ∃ u, J.t + 1 ≤ u ∧ u ≤ J.s ∧ (q u).1 = (a, y) := by
  have ⟨ht1, hts, hcol_exit, hcol_prev, hval_eq, hall⟩ := J.exitTime_spec ha1 ham
  dsimp only [JumpData.low, JumpData.high]
  split_ifs with hlt
  · have ⟨ht1', _, hcol', hcol_prev', _, hall'⟩ :=
      J.exitTime_spec (by omega : 1 ≤ a + 1) (by omega)
    have hu_le : J.exitTime (a + 1) ≤ J.exitTime a - 1 := by
      have hle_exit : J.exitTime (a + 1) ≤ J.exitTime a := by
        by_contra hgt
        have := hall' (J.exitTime a) (by omega) (by omega)
        omega
      have hne_exit : J.exitTime (a + 1) ≠ J.exitTime a := by
        intro heq
        rw [heq, hcol_prev] at hcol_prev'
        omega
      omega
    have hu2_lt : J.exitTime a - 1 < J.exitTime a := by omega
    have hstay : ∀ u, J.exitTime (a + 1) ≤ u → u ≤ J.exitTime a - 1 → (q u).1.1 = a := by
      intro u hu1 hu2
      have hge := hall u (by omega) (by omega)
      have hle' : (q u).1.1 ≤ a := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu1
        induction d with
        | zero => simp only [Nat.add_zero]; omega
        | succ d ihd =>
          have ih_val := ihd (by omega)
          have hpos := hall (J.exitTime (a + 1) + d) (by omega) (by omega)
          have hadj := q.adj' (J.exitTime (a + 1) + d)
          have hidx : J.exitTime (a + 1) + d + 1 = J.exitTime (a + 1) + (d + 1) := by omega
          rw [hidx] at hadj
          rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _, _⟩
          · omega
          · omega
          · omega
      omega
    obtain ⟨hmono, hcov⟩ :=
      J.col_segment (by omega) hu2_lt hu_le ha1 ham hstay
    rw [← hval_eq] at hmono hcov
    refine ⟨hmono, fun y hy1 hy2 ↦ ?_⟩
    obtain ⟨u, hu1, hu2, hqu⟩ := hcov y hy1 hy2
    exact ⟨u, by omega, by omega, hqu⟩
  · have hm_eq : a = J.m := by omega
    subst hm_eq
    have hu_le : J.t + 1 ≤ J.exitTime J.m - 1 := by omega
    have hu2_lt : J.exitTime J.m - 1 < J.exitTime J.m := by omega
    have hstay : ∀ u, J.t + 1 ≤ u → u ≤ J.exitTime J.m - 1 → (q u).1.1 = J.m := by
      intro u hu1 hu2
      have hge := hall u hu1 (by omega)
      have hle' : (q u).1.1 ≤ J.m := by
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hu1
        induction d with
        | zero => simp [J.ht1_col]
        | succ d ihd =>
          have ih_val := ihd (by omega)
          have hadj := q.adj' (J.t + 1 + d)
          have hidx : J.t + 1 + d + 1 = J.t + 1 + (d + 1) := by omega
          rw [hidx] at hadj
          have hpos := J.hmid_pos (J.t + 1 + d) (by omega) (by omega)
          rcases hadj with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h1, _, _⟩
          · omega
          · omega
          · omega
      omega
    obtain ⟨hmono, hcov⟩ :=
      J.col_segment le_rfl hu2_lt hu_le J.hm le_rfl hstay
    rw [J.ht1_val, ← hval_eq] at hmono hcov
    refine ⟨hmono, fun y hy1 hy2 ↦ ?_⟩
    obtain ⟨u, hu1, hu2, hqu⟩ := hcov y hy1 hy2
    exact ⟨u, hu1, by omega, hqu⟩

private def JumpData.barrierSet {q : ParamRay counterexampleDigraph}
    (J : JumpData q) : Set CounterexampleVertex :=
  {v | (v.1.1 = 0 ∧ v.1.2 < J.H) ∨ (1 ≤ v.1.1 ∧ v.1.1 ≤ J.m ∧ v.1.2 < J.high v.1.1)}

private lemma JumpData.barrierSet_finite {q : ParamRay counterexampleDigraph} (J : JumpData q) :
    J.barrierSet.Finite := by
  let M := max J.H (Finset.sup (Finset.range (J.m + 1)) J.high)
  let F : Finset CounterexampleVertex :=
    ((Finset.range (J.m + 1)) ×ˢ (Finset.range M)).attach.filterMap
      (fun p ↦ if h : tri p.1.1 ≤ p.1.2 then some (mkVert p.1.1 p.1.2 h) else none)
      (by
        rintro ⟨⟨a₁, b₁⟩, _⟩ ⟨⟨a₂, b₂⟩, _⟩ v hv₁ hv₂
        split_ifs at hv₁ hv₂ with h₁ h₂
        · have heq := mkVert_inj (Option.some.inj (hv₁.trans hv₂.symm))
          exact Subtype.ext (Prod.ext heq.1 heq.2)
        · nomatch hv₂
        · nomatch hv₁
        · nomatch hv₁)
  refine (Finset.finite_toSet F).subset fun v hv ↦ ?_
  have hb_lt : v.1.2 < M := by
    rcases hv with ⟨_, hlt⟩ | ⟨_, ham, hlt⟩
    · exact lt_of_lt_of_le hlt (le_max_left _ _)
    · have hsup : J.high v.1.1 ≤ Finset.sup (Finset.range (J.m + 1)) J.high :=
        Finset.le_sup (Finset.mem_range.mpr (by omega))
      exact lt_of_lt_of_le (lt_of_lt_of_le hlt hsup) (le_max_right _ _)
  have ha_lt : v.1.1 < J.m + 1 := by
    rcases hv with ⟨ha0, _⟩ | ⟨_, ham, _⟩ <;> omega
  simp only [F, Finset.coe_filterMap, Set.mem_ofPred_eq, Finset.mem_attach, true_and]
  refine ⟨⟨(v.1.1, v.1.2), Finset.mem_product.mpr
    ⟨Finset.mem_range.mpr ha_lt, Finset.mem_range.mpr hb_lt⟩⟩, ?_⟩
  simp [v.2, mkVert]

private lemma JumpData.barrier_step {q : ParamRay counterexampleDigraph} (J : JumpData q)
    {v w : CounterexampleVertex} (hv : v ∈ J.barrierSet)
    (hv_not : ∀ u, J.t + 1 ≤ u → u ≤ J.s → q u ≠ v)
    (hadj : counterexampleAdj w v) : w ∈ J.barrierSet := by
  rcases hv with ⟨ha0, hyH⟩ | ⟨ha1, ham, hyh⟩
  · rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, ha_pos, _⟩
    · exact .inl ⟨by omega, by omega⟩
    · have hw1 : w.1.1 = 1 := by omega
      have hm1 : 1 ≤ J.m := J.hm
      refine .inr ⟨by omega, by omega, ?_⟩
      rw [hw1, J.high_one]
      omega
    · omega
  · have hy_lt_low : v.1.2 < J.low v.1.1 := by
      by_contra hge
      obtain ⟨u, hu1, hu2, hqu⟩ := (J.segment_properties ha1 ham).2 v.1.2 (by omega) (by omega)
      exact hv_not u hu1 hu2 (Subtype.ext hqu)
    rcases hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨hw0, _, r', hr', hw_val, hv_val⟩
    · exact .inr ⟨by omega, by omega, by rw [← h1]; omega⟩
    · have hw_tri : tri (v.1.1 + 1) ≤ w.1.2 := h1 ▸ w.2
      by_cases hlast : v.1.1 = J.m
      · dsimp only [JumpData.low] at hy_lt_low
        rw [ite_eq_right (by omega)] at hy_lt_low
        rw [hlast, tri_succ] at hw_tri
        have := J.hr
        omega
      · dsimp only [JumpData.low] at hy_lt_low
        rw [ite_eq_left (by omega)] at hy_lt_low
        refine .inr ⟨by omega, by omega, ?_⟩
        rw [h1, ← h2]
        exact hy_lt_low
    · refine .inl ⟨hw0, ?_⟩
      by_cases hlast : v.1.1 = J.m
      · dsimp only [JumpData.low] at hy_lt_low
        rw [ite_eq_right (by omega)] at hy_lt_low
        rw [hlast] at hv_val hw_val
        have hr_lt : r' < J.r := by omega
        have h1 : tri (J.m + 1) + r' < tri (J.m + 1) + J.r := by omega
        rw [hw_val]
        exact h1.trans J.hBH
      · have htri_le : tri (v.1.1 + 2) ≤ tri (J.m + 1) := tri_mono (by omega)
        have h1 : tri (v.1.1 + 1) + r' < tri (v.1.1 + 2) := tri_add_lt_tri_succ (by omega)
        rw [hw_val]
        exact (lt_of_lt_of_le h1 htri_le).trans (lt_of_le_of_lt (Nat.le_add_right _ _) J.hBH)

private lemma JumpData.ray_avoids_barrier_after {q : ParamRay counterexampleDigraph}
    (J : JumpData q) {u : ℕ} (hu : J.s ≤ u) : q u ∉ J.barrierSet := by
  intro hmem
  let P (d : ℕ) : Prop := q (J.s + d) ∈ J.barrierSet
  have hP : ∃ d, P d := by
    refine ⟨u - J.s, ?_⟩
    dsimp [P]
    rw [Nat.add_sub_of_le hu]
    exact hmem
  classical
  let d₀ := Nat.find hP
  have hd₀ : q (J.s + d₀) ∈ J.barrierSet := Nat.find_spec hP
  have hd₀_pos : 1 ≤ d₀ := by
    by_contra h0
    have h0' : d₀ = 0 := by omega
    simp only [h0', Nat.add_zero] at hd₀
    rcases hd₀ with ⟨_, hlt⟩ | ⟨ha1, _, _⟩
    · rw [J.hs_val] at hlt; omega
    · rw [J.hs_col] at ha1; omega
  have hprev_not : q (J.s + (d₀ - 1)) ∉ J.barrierSet :=
    Nat.find_min hP (show d₀ - 1 < d₀ by omega)
  have hnot_seg : ∀ w, J.t + 1 ≤ w → w ≤ J.s → q w ≠ q (J.s + d₀) := by
    intro w _ hw2 heq
    have := q.injective' heq
    omega
  have hadj := q.adj' (J.s + (d₀ - 1))
  have hidx : J.s + (d₀ - 1) + 1 = J.s + d₀ := by omega
  rw [hidx] at hadj
  exact hprev_not (J.barrier_step hd₀ hnot_seg hadj)

private noncomputable def nextJumpAfter
    (q : ParamRay counterexampleDigraph)
    (hnc : ¬∃ T₀ a₀, ∀ t ≥ T₀, (q t).1.1 = a₀)
    (t₀ : ℕ) (ht₀_col : (q t₀).1.1 = 0)
    (hbelow : ∀ u ≥ t₀, (q u).1.1 = 0 → (q t₀).1.2 ≤ (q u).1.2) :
    {J : JumpData q // t₀ ≤ J.t} := by
  classical
  have hex_ne : ∃ t ≥ t₀, (q t).1.1 ≠ 0 := by
    by_contra hall; push Not at hall; exact hnc ⟨t₀, 0, hall⟩
  let P_ne (d : ℕ) : Prop := (q (t₀ + d)).1.1 ≠ 0
  have hP_ne : ∃ d, P_ne d := by
    rcases hex_ne with ⟨t', ht', hne⟩
    refine ⟨t' - t₀, ?_⟩
    dsimp [P_ne]
    rw [Nat.add_sub_of_le ht']
    exact hne
  let d_jump := Nat.find hP_ne
  have hd_jump_ne : (q (t₀ + d_jump)).1.1 ≠ 0 := Nat.find_spec hP_ne
  have hd_jump_pos : 1 ≤ d_jump := by
    by_contra h0
    have : d_jump = 0 := by omega
    simp [this, ht₀_col] at hd_jump_ne
  let t := t₀ + (d_jump - 1)
  have ht_col : (q t).1.1 = 0 := by
    by_contra hne
    exact Nat.find_min hP_ne (show d_jump - 1 < d_jump by omega) hne
  have hcol_climb : ∀ k, k ≤ d_jump - 1 →
      (q (t₀ + k)).1.1 = 0 ∧ (q (t₀ + k)).1.2 = (q t₀).1.2 + k := by
    intro k hk
    induction k with
    | zero => exact ⟨ht₀_col, rfl⟩
    | succ k ih =>
      obtain ⟨ha_prev, hb_prev⟩ := ih (by omega)
      have ha_curr : (q (t₀ + (k + 1))).1.1 = 0 := by
        by_contra hne
        exact Nat.find_min hP_ne (show k + 1 < d_jump by omega) hne
      have hadj_k := q.adj' (t₀ + k)
      have hidx_k : t₀ + k + 1 = t₀ + (k + 1) := by omega
      rw [hidx_k] at hadj_k
      rcases hadj_k with ⟨_, h2⟩ | ⟨h1, _⟩ | ⟨_, hm', _⟩
      · exact ⟨ha_curr, by omega⟩
      · omega
      · omega
  have ht_idx : t + 1 = t₀ + d_jump := by omega
  have hadj_t := q.adj' t
  rw [ht_idx] at hadj_t
  obtain ⟨_, hm, hr_ex⟩ :
      (q t).1.1 = 0 ∧ 1 ≤ (q (t + 1)).1.1 ∧ ∃ r < (q (t + 1)).1.1 + 1,
        (q t).1.2 = tri ((q (t + 1)).1.1 + 1) + r ∧ (q (t + 1)).1.2 = tri (q (t + 1)).1.1 + r := by
    rw [ht_idx]
    rcases hadj_t with ⟨h1, _⟩ | ⟨h1, _⟩ | hdiag
    · omega
    · omega
    · exact hdiag
  let r := Classical.choose hr_ex
  have hr_spec := Classical.choose_spec hr_ex
  have hex_ret := ray_reaches_col_zero_of_not_const q hnc (t + 1)
  let P_ret (d : ℕ) : Prop := (q (t + 1 + d)).1.1 = 0
  have hP_ret : ∃ d, P_ret d := by
    rcases hex_ret with ⟨s', hs', h0⟩
    refine ⟨s' - (t + 1), ?_⟩
    dsimp [P_ret]
    rw [Nat.add_sub_of_le hs']
    exact h0
  let d_ret := Nat.find hP_ret
  let s := t + 1 + d_ret
  have hs_col : (q s).1.1 = 0 := Nat.find_spec hP_ret
  have hd_pos : 1 ≤ d_ret := by
    by_contra h0
    have : d_ret = 0 := by omega
    simp [s, this] at hs_col
    omega
  have hmid_pos : ∀ u, t + 1 ≤ u → u < s → 1 ≤ (q u).1.1 := by
    intro u hu1 hu2
    by_contra h0
    have := Nat.find_min hP_ret (show u - (t + 1) < d_ret by omega)
    dsimp [P_ret] at this
    rw [Nat.add_sub_of_le hu1] at this
    exact this (by omega)
  have hBH : tri ((q (t + 1)).1.1 + 1) + r < (q s).1.2 := by
    rw [← hr_spec.2.1]
    have hs_ge_t0 : (q t₀).1.2 ≤ (q s).1.2 := hbelow s (by dsimp [s, t]; omega) hs_col
    by_contra hle
    obtain ⟨_, hct⟩ := hcol_climb (d_jump - 1) le_rfl
    have hct' : (q t).1.2 = (q t₀).1.2 + (d_jump - 1) := hct
    have hsub_le : (q s).1.2 - (q t₀).1.2 ≤ d_jump - 1 := by omega
    obtain ⟨ha_k, hb_k⟩ := hcol_climb ((q s).1.2 - (q t₀).1.2) hsub_le
    have hq_eq : q (t₀ + ((q s).1.2 - (q t₀).1.2)) = q s :=
      Subtype.ext (Prod.ext (ha_k.trans hs_col.symm) (by omega))
    have hinj := q.injective' hq_eq
    have hs_eq : s = t + 1 + d_ret := rfl
    have ht_eq : t = t₀ + (d_jump - 1) := rfl
    omega
  refine ⟨⟨t, s, (q (t + 1)).1.1, r, (q s).1.2, by dsimp [s]; omega, hm, hr_spec.1,
    ht_col, hr_spec.2.1, rfl, hr_spec.2.2, hs_col, rfl, hmid_pos, hBH⟩, by dsimp [t]; omega⟩

private lemma every_ray_intersects_every_antiRay
    (q : ParamRay counterexampleDigraph) (p : ParamAntiRay counterexampleDigraph) :
    ∃ n m : ℕ, q n = p m := by
  by_cases hconst : ∃ T₀ a₀, ∀ t ≥ T₀, (q t).1.1 = a₀
  · rcases hconst with ⟨T₀, a₀, ha₀⟩
    exact ray_eventually_const_col_intersects q p T₀ a₀ ha₀
  · classical
    let P0 (y : ℕ) : Prop := ∃ t, (q t).1.1 = 0 ∧ (q t).1.2 = y
    have hP0 : ∃ y, P0 y := by
      obtain ⟨t, _, h0⟩ := ray_reaches_col_zero_of_not_const q hconst 0
      exact ⟨(q t).1.2, t, h0, rfl⟩
    let y_min := Nat.find hP0
    have hy_min_spec := Nat.find_spec hP0
    let t_min := Classical.choose hy_min_spec
    have ht_min : (q t_min).1.1 = 0 ∧ (q t_min).1.2 = y_min := Classical.choose_spec hy_min_spec
    have hmin_le : ∀ t, (q t).1.1 = 0 → y_min ≤ (q t).1.2 := fun t h0 ↦
      Nat.find_min' hP0 ⟨t, h0, rfl⟩
    let stepJump (prev : JumpData q) :
        {J : JumpData q // prev.s ≤ J.t ∧ prev.H < J.H} :=
      let J_next := nextJumpAfter q hconst prev.s prev.hs_col
        (fun u hu hu0 ↦ by
          rw [prev.hs_val]
          by_contra hlt
          exact prev.ray_avoids_barrier_after hu (.inl ⟨hu0, by omega⟩))
      have hH_gt : prev.H < J_next.1.H := by
        have h1 : tri (J_next.1.m + 1) + J_next.1.r < J_next.1.H := J_next.1.hBH
        have h2 : prev.H ≤ (q J_next.1.t).1.2 := by
          by_contra hlt
          exact prev.ray_avoids_barrier_after J_next.2 (.inl ⟨J_next.1.ht_col, by omega⟩)
        rw [J_next.1.ht_val] at h2
        omega
      ⟨J_next.1, J_next.2, hH_gt⟩
    let J0 : JumpData q := (nextJumpAfter q hconst t_min ht_min.1
      (fun u _ hu0 ↦ by rw [ht_min.2]; exact hmin_le u hu0)).1
    let seq : ℕ → JumpData q := Nat.rec J0 fun _ prev ↦ (stepJump prev).1
    have hseq_mono : ∀ K, J0.H + K ≤ (seq K).H := by
      intro K
      induction K with
      | zero => exact le_rfl
      | succ K ih =>
        have hgt := (stepJump (seq K)).2.2
        change (seq K).H < (seq (K + 1)).H at hgt
        omega
    obtain ⟨u₀, hu₀_col, _⟩ := antiRay_col_unbounded p 0 0
    have hJ0_pos : 1 ≤ J0.H := by have := J0.hBH; omega
    have hJK_bound : (p u₀).1.2 < (seq (p u₀).1.2).H := by
      have := hseq_mono (p u₀).1.2
      omega
    have hp_in : p u₀ ∈ (seq (p u₀).1.2).barrierSet := .inl ⟨hu₀_col, hJK_bound⟩
    by_contra hdisj
    push Not at hdisj
    have hp_stay : ∀ d : ℕ, p (u₀ + d) ∈ (seq (p u₀).1.2).barrierSet := by
      intro d
      induction d with
      | zero => exact hp_in
      | succ d ih =>
        have hadj := p.adj' (u₀ + d)
        have hidx : u₀ + d + 1 = u₀ + (d + 1) := by omega
        rw [hidx] at hadj
        exact (seq (p u₀).1.2).barrier_step ih (fun w _ _ hqw ↦ hdisj w (u₀ + d) hqw) hadj
    have hsub : Set.range (fun d ↦ p (u₀ + d)) ⊆ (seq (p u₀).1.2).barrierSet := by
      rintro _ ⟨d, rfl⟩; exact hp_stay d
    exact (Set.infinite_range_of_injective
      (p.injective'.comp (add_right_injective u₀)))
      ((seq (p u₀).1.2).barrierSet_finite.subset hsub)

end RayAntiRayIntersection

/-! ### 5. Main Counterexample Theorem, Joint Ubiquity Problem, and Double-Ray Glueing -/

section MainResults

/-- **Theorem (`\label{thm:InfRaysInfAntiRays}`)**: There exists a planar digraph `D`
(`counterexampleDigraph`) containing infinitely many pairwise vertex-disjoint rays and infinitely
many pairwise vertex-disjoint anti-rays such that every ray in `D` shares a vertex with every
anti-ray in `D`. -/
theorem thm_infRaysInfAntiRays :
    ∃ (V : Type) (D : Digraph V),
      (∃ R : ℕ → Subgraph D,
        (∀ i, (R i).IsRay) ∧ Pairwise fun i j ↦ (R i).VertexDisjoint (R j)) ∧
      (∃ Q : ℕ → Subgraph D,
        (∀ i, (Q i).IsAntiRay) ∧ Pairwise fun i j ↦ (Q i).VertexDisjoint (Q j)) ∧
      ∀ R Q : Subgraph D, R.IsRay → Q.IsAntiRay → ¬R.VertexDisjoint Q := by
  refine ⟨CounterexampleVertex, counterexampleDigraph,
    ⟨fun i ↦ (verticalRay i).toSubgraph,
      fun i ↦ (verticalRay i).isRay_toSubgraph, verticalRay_pairwise_disjoint⟩,
    ⟨fun i ↦ (diagonalAntiRay i).toSubgraph,
      fun i ↦ (paramAntiRayEquiv counterexampleDigraph (diagonalAntiRay i)).2,
      diagonalAntiRay_pairwise_disjoint⟩,
    fun R Q hR hQ hdisj ↦ ?_⟩
  let r := (paramRayEquiv counterexampleDigraph).symm ⟨R, hR⟩
  let q := (paramAntiRayEquiv counterexampleDigraph).symm ⟨Q, hQ⟩
  have hr : r.toSubgraph = R :=
    congrArg Subtype.val ((paramRayEquiv counterexampleDigraph).apply_symm_apply ⟨R, hR⟩)
  have hq : q.toSubgraph = Q :=
    congrArg Subtype.val ((paramAntiRayEquiv counterexampleDigraph).apply_symm_apply ⟨Q, hQ⟩)
  obtain ⟨n, m, heq⟩ := every_ray_intersects_every_antiRay r q
  have hn : r n ∈ R.verts := by rw [← hr]; exact ⟨n, rfl⟩
  have hm : q m ∈ Q.verts := by rw [← hq]; exact ⟨m, rfl⟩
  rw [Subgraph.vertexDisjoint_def, Set.disjoint_left] at hdisj
  exact hdisj hn (heq ▸ hm)

/-- Forward ray `n ↦ ℓ (n : ℤ)` extracted from a parameterized double ray `ℓ`. -/
def ParamDoubleRay.forwardRay {V : Type*} {D : Digraph V} (ℓ : ParamDoubleRay D) :
    ParamRay D where
  toFun n := ℓ (n : ℤ)
  injective' m n h := Int.ofNat.inj (ℓ.injective' h)
  adj' n := by
    have hadj := ℓ.adj' (n : ℤ)
    simpa [Nat.cast_add] using hadj

/-- Backward anti-ray `n ↦ ℓ (-(n : ℤ))` extracted from a parameterized double ray `ℓ`. -/
def ParamDoubleRay.backwardAntiRay {V : Type*} {D : Digraph V} (ℓ : ParamDoubleRay D) :
    ParamAntiRay D where
  toFun n := ℓ (-(n : ℤ))
  injective' m n h := by
    have := ℓ.injective' h
    omega
  adj' n := by
    have hadj := ℓ.adj' (-((n + 1 : ℕ) : ℤ))
    have hidx : -((n + 1 : ℕ) : ℤ) + 1 = -(n : ℤ) := by omega
    rw [hidx] at hadj
    exact hadj

/-- **Problem (`\label{prob:ubiquity:rays+anti}`)**: If a digraph `D` has an end `ω` such that `D`
contains for all `n : ℕ` a set of `n` rays and `n` anti-rays that are all pairwise
vertex-disjoint and lie in `ω`, does there exist a set of infinitely many rays and infinitely
many anti-rays in `ω` that are all pairwise vertex-disjoint? -/
def JointRaysAntiRaysUbiquityProblem.{v₁} : Prop :=
  ∀ {V : Type v₁} (D : Digraph V) (ω : End D),
    (∀ n : ℕ, ∃ (R Q : Fin n → Subgraph D),
      (∀ i, R i ∈ ω.rays) ∧
      (∀ i, Q i ∈ ω.antiRays) ∧
      (Pairwise fun i j ↦ (R i).VertexDisjoint (R j)) ∧
      (Pairwise fun i j ↦ (Q i).VertexDisjoint (Q j)) ∧
      (∀ i j, (R i).VertexDisjoint (Q j))) →
    ∃ (R Q : ℕ → Subgraph D),
      (∀ i, R i ∈ ω.rays) ∧
      (∀ i, Q i ∈ ω.antiRays) ∧
      (Pairwise fun i j ↦ (R i).VertexDisjoint (R j)) ∧
      (Pairwise fun i j ↦ (Q i).VertexDisjoint (Q j)) ∧
      (∀ i j, (R i).VertexDisjoint (Q j))

/-- **Gut–Krill–Reich Double-Ray Ubiquity Problem (`\label{prob:GKR1.3}`)**: whether the
consistently oriented double ray is ubiquitous. -/
def DoubleRayUbiquityProblem.{v₁} : Prop :=
  GutKrillReichDoubleRayUbiquityConjecture.{v₁}

end MainResults

end Papers.arxiv_2412_01514
