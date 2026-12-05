module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jarek Kędra, Assaf Libman, "Are free groups
   of different ranks bi-invariantly quasi-isometric?", arXiv:2407.18027,
   https://arxiv.org/abs/2407.18027, DOI: https://doi.org/10.1017/s0017089524000429. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import TauCeti.Combinatorics.Graph.Stallings.Construction
public import TauCeti.Combinatorics.Graph.Stallings.Coset.Embedding
public import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.GroupTheory.Index

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases

/-!
# Killer Words and Stallings Core Path Extension

Formalization of Lemma 3.5 (`\label{lem:Pagliantini Rolli}`) and Appendix A (Lemma A.1
`\label{lem:continue path}`, Theorem A.2 `\label{T:killer}`, and Example A.3 `\label{E:killer}`)
from Kędra and Libman, *Are free groups of different ranks bi-invariantly quasi-isometric?*,
under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2407.18027».exists_isReduced_path_prefix`: Lemma A.1, continuing any reduced path
  in a finite connected Serre graph of minimum vertex valence at least `2` to reach any target
  vertex without backtracking.
- `Papers.«arxiv-2407.18027».IsKillerWord`: predicate asserting that a non-identity reduced word
  does not occur as a contiguous subword in any element of a subgroup `G ≤ FreeGroup α`.
- `Papers.«arxiv-2407.18027».exists_isKillerWord_of_fg_of_infiniteIndex`: Theorem A.2, existence of
  a killer word for every finitely generated subgroup of infinite index in a free group of rank
  at least `2`.
- `Papers.«arxiv-2407.18027».exists_isKillerWord_pagliantini_rolli`: Lemma 3.5 for
  `FreeGroup (Fin n)`.
- `Papers.«arxiv-2407.18027».exStallingsGraph`, `Papers.«arxiv-2407.18027».isKillerWord_ex`, and
  `Papers.«arxiv-2407.18027».isKillerWord_ex_cyclicallyReduced`: Example A.3.
-/

set_option linter.style.longFile 1700

@[expose] public section

namespace Papers.arxiv_2407_18027

open TauCeti

/-! ### Appendix A, Lemma A.1: Reduced Path Extension in Finite Graphs -/

section ContinuePath

@[simp] private lemma word_length_eq {α : Type*} (S : StallingsGraph α) {a b : S.graph.V}
    (p : S.graph.Path a b) : (S.word p).length = p.length := by
  induction p with | nil => simp | cons _ _ ih => simp [ih]

@[simp] private lemma path_length_reverse {V : Type*} [Quiver V] [Quiver.HasInvolutiveReverse V]
    {a b : V} (p : Quiver.Path a b) : p.reverse.length = p.length := by
  induction p with | nil => simp | cons _ _ ih => simp [Quiver.Path.reverse, ih, Nat.add_comm]
private lemma path_split_at {V : Type*} [Quiver V] :
    ∀ {a b : V} (p : Quiver.Path a b) (k : ℕ), k ≤ p.length →
      ∃ (x : V) (p₁ : Quiver.Path a x) (p₂ : Quiver.Path x b), p = p₁.comp p₂ ∧ p₁.length = k
  | a, _, .nil, k, hk => by
    have hk0 : k = 0 := by simpa using hk
    subst hk0; exact ⟨a, .nil, .nil, rfl, rfl⟩
  | a, b, .cons p e, k, hk => by
    rw [Quiver.Path.length_cons] at hk
    by_cases hkeq : k = p.length + 1
    · subst hkeq; exact ⟨b, p.cons e, .nil, by simp, by simp⟩
    · obtain ⟨x, p₁, p₂, rfl, hp₁⟩ := path_split_at p k (by omega)
      exact ⟨x, p₁, p₂.cons e, by simp [Quiver.Path.comp_cons], hp₁⟩

private noncomputable def pathVertexAt {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) (k : ℕ) (hk : k ≤ p.length) : V :=
  (path_split_at p k hk).choose
private lemma pathVertexAt_spec {V : Type*} [Quiver V] {a b : V}
    (p : Quiver.Path a b) (k : ℕ) (hk : k ≤ p.length) :
    ∃ (p₁ : Quiver.Path a (pathVertexAt p k hk)) (p₂ : Quiver.Path (pathVertexAt p k hk) b),
      p = p₁.comp p₂ ∧ p₁.length = k :=
  (path_split_at p k hk).choose_spec
private lemma path_comp_prefix_endpoint {V : Type*} [Quiver V] {a b : V} :
    ∀ {x₁ x₂ : V} (p₁ : Quiver.Path a x₁) (q₁ : Quiver.Path x₁ b)
      (p₂ : Quiver.Path a x₂) (q₂ : Quiver.Path x₂ b),
      p₁.comp q₁ = p₂.comp q₂ → p₁.length = p₂.length → x₁ = x₂
  | _, _, _, .nil, _, .nil, _, _ => rfl
  | _, _, p₁, .nil, p₂, .cons _ _, hcomp, hlen => by
    have := congrArg Quiver.Path.length hcomp; simp at this; omega
  | _, _, p₁, .cons _ _, p₂, .nil, hcomp, hlen => by
    have := congrArg Quiver.Path.length hcomp; simp at this; omega
  | _, _, p₁, .cons q₁' _, p₂, .cons q₂' _, hcomp, hlen => by
    rw [Quiver.Path.comp_cons, Quiver.Path.comp_cons, Quiver.Path.cons.injEq] at hcomp
    rcases hcomp with ⟨rfl, hprev, _⟩
    exact path_comp_prefix_endpoint p₁ q₁' p₂ q₂' (eq_of_heq hprev) hlen
private lemma exists_loop_decomp_of_card_le {V : Type*} [Quiver V] [Finite V]
    {a b : V} (p : Quiver.Path a b) (hlen : Nat.card V ≤ p.length) :
    ∃ (x : V) (p₁ : Quiver.Path a x) (p₂ : Quiver.Path x x) (p₃ : Quiver.Path x b),
      p = (p₁.comp p₂).comp p₃ ∧ 1 ≤ p₂.length := by
  classical
  have hfin : Fintype V := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hlen
  let N := Fintype.card V
  let f : Fin (N + 1) → V := fun i => pathVertexAt p i.1 (by omega)
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp [N])
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  obtain ⟨q₁, q₂, hq, hq₁⟩ := pathVertexAt_spec p j.1 (by omega)
  obtain ⟨x₁, p₁, p₂, hp, hp₁⟩ := path_split_at q₁ i.1 (by omega)
  obtain ⟨r₁, r₂, hr, hr₁⟩ := pathVertexAt_spec p i.1 (by omega)
  have htot2 : p = p₁.comp (p₂.comp q₂) := by
    have hq' := hq; rw [hp, Quiver.Path.comp_assoc] at hq'; exact hq'
  have hx₁ : x₁ = pathVertexAt p j.1 (by omega) :=
    (path_comp_prefix_endpoint r₁ r₂ p₁ (p₂.comp q₂)
      (hr.symm.trans htot2) (hr₁.trans hp₁.symm)).symm.trans heq
  have hp₂_len : 1 ≤ p₂.length := by
    have := congrArg Quiver.Path.length hp; simp at this; omega
  have haux : ∀ (y : V) (q₁' : Quiver.Path a y) (q₂' : Quiver.Path y b)
      (p₂' : Quiver.Path x₁ y), p = q₁'.comp q₂' → q₁' = p₁.comp p₂' → 1 ≤ p₂'.length →
      x₁ = y → ∃ (z : V) (r₁ : Quiver.Path a z) (r₂ : Quiver.Path z z) (r₃ : Quiver.Path z b),
        p = (r₁.comp r₂).comp r₃ ∧ 1 ≤ r₂.length := by
    rintro _ q₁' q₂' p₂' hq' hp' hlen' rfl
    exact ⟨x₁, p₁, p₂', q₂', hq'.trans (congrArg (·.comp q₂') hp'), hlen'⟩
  exact haux (pathVertexAt p j.1 (by omega)) q₁ q₂ p₂ hq hp hp₂_len hx₁
private lemma path_exists_head_of_length_pos {V : Type*} [Quiver V] :
    ∀ {a b : V} (p : Quiver.Path a b), 1 ≤ p.length →
      ∃ (c : V) (e : Quiver.Hom a c) (q : Quiver.Path c b), p = e.toPath.comp q
  | _, _, .nil, h => by simp at h
  | a, b, .cons p e, _ => by
    cases p with
    | nil => exact ⟨b, e, .nil, by simp [Quiver.Hom.toPath]⟩
    | cons p' f =>
      obtain ⟨x, g, q, hq⟩ := path_exists_head_of_length_pos (p'.cons f) (by simp)
      exact ⟨x, g, q.cons e, by rw [hq, Quiver.Path.comp_cons]⟩
private lemma path_exists_last_of_length_pos {V : Type*} [Quiver V] :
    ∀ {a b : V} (p : Quiver.Path a b), 1 ≤ p.length →
      ∃ (c : V) (q : Quiver.Path a c) (e : Quiver.Hom c b), p = q.cons e
  | _, _, .nil, h => by simp at h
  | _, _, .cons q e, _ => ⟨_, q, e, rfl⟩
private lemma length_pos_of_mem_darts_head? {Γ : SerreGraph} {u v : Γ.V} (p : Γ.Path u v)
    {e : Γ.E} (he : e ∈ (SerreGraph.Path.darts Γ p).head?) : 1 ≤ p.length := by
  cases p with
  | nil => rw [SerreGraph.Path.darts_nil] at he; simp at he
  | cons _ _ => simp
private lemma darts_ne_nil_of_length_ne_zero {Γ : SerreGraph} {u v : Γ.V} (p : Γ.Path u v)
    (hp : p.length ≠ 0) : SerreGraph.Path.darts Γ p ≠ [] := by
  cases p with
  | nil => exact absurd rfl hp
  | cons _ _ => rw [SerreGraph.Path.darts_cons]; simp
private lemma path_extend_one (Γ : SerreGraph)
    (hval : ∀ v : Γ.V, ∃ e₁ e₂ : Γ.E, Γ.src e₁ = v ∧ Γ.src e₂ = v ∧ e₁ ≠ e₂)
    {u₀ v : Γ.V} (p : Γ.Path u₀ v) (hp : SerreGraph.Path.IsReduced Γ p) :
    ∃ (w : Γ.V) (e : Quiver.Hom v w), SerreGraph.Path.IsReduced Γ (p.cons e) := by
  cases p with
  | nil =>
    obtain ⟨e₁, _, hs₁, _, _⟩ := hval u₀; subst hs₁
    exact ⟨_, Γ.dart e₁, by simpa [Quiver.Hom.toPath] using SerreGraph.Path.isReduced_toPath Γ _⟩
  | cons q f =>
    obtain ⟨e₁, e₂, hs₁, hs₂, hne⟩ := hval v
    by_cases h1 : e₁ = Γ.rev f.1
    · subst hs₂; exact ⟨_, Γ.dart e₂, (SerreGraph.Path.isReduced_cons_cons Γ q f _).mpr
        ⟨hp, by simpa only [SerreGraph.dart_val, h1] using hne.symm⟩⟩
    · subst hs₁; exact ⟨_, Γ.dart e₁, (SerreGraph.Path.isReduced_cons_cons Γ q f _).mpr
        ⟨hp, by simpa only [SerreGraph.dart_val] using h1⟩⟩
private lemma exists_isReduced_ext_of_length (Γ : SerreGraph)
    (hval : ∀ v : Γ.V, ∃ e₁ e₂ : Γ.E, Γ.src e₁ = v ∧ Γ.src e₂ = v ∧ e₁ ≠ e₂)
    {u₀ u : Γ.V} (γ : Γ.Path u₀ u) (hγ : SerreGraph.Path.IsReduced Γ γ) :
    ∀ n : ℕ, ∃ (w : Γ.V) (π : Γ.Path u w),
      π.length = n ∧ SerreGraph.Path.IsReduced Γ (γ.comp π)
  | 0 => ⟨u, .nil, rfl, by simpa using hγ⟩
  | n + 1 => by
    obtain ⟨w, π, hlen, hred⟩ := exists_isReduced_ext_of_length Γ hval γ hγ n
    obtain ⟨z, e, hred'⟩ := path_extend_one Γ hval (γ.comp π) hred
    exact ⟨z, π.cons e, by simp [hlen], by simpa only [Quiver.Path.comp_cons] using hred'⟩
private lemma exists_min_selfIntersecting_ext (Γ : SerreGraph) [Finite Γ.V]
    (hval : ∀ v : Γ.V, ∃ e₁ e₂ : Γ.E, Γ.src e₁ = v ∧ Γ.src e₂ = v ∧ e₁ ≠ e₂)
    {u₀ u : Γ.V} (γ : Γ.Path u₀ u) (hγ : SerreGraph.Path.IsReduced Γ γ) :
    ∃ (x : Γ.V) (π₁ : Γ.Path u x) (π₂ : Γ.Path x x),
      1 ≤ π₂.length ∧ SerreGraph.Path.IsReduced Γ (γ.comp (π₁.comp π₂)) ∧
      ∀ (y : Γ.V) (ρ₁ : Γ.Path u y) (ρ₂ : Γ.Path y y),
        1 ≤ ρ₂.length → SerreGraph.Path.IsReduced Γ (γ.comp (ρ₁.comp ρ₂)) →
        π₁.length + π₂.length ≤ ρ₁.length + ρ₂.length := by
  classical
  let P : ℕ → Prop := fun n => ∃ (x : Γ.V) (π₁ : Γ.Path u x) (π₂ : Γ.Path x x),
    π₁.length + π₂.length = n ∧ 1 ≤ π₂.length ∧ SerreGraph.Path.IsReduced Γ (γ.comp (π₁.comp π₂))
  have hex : ∃ n, P n := by
    obtain ⟨w, π, hlen, hred⟩ := exists_isReduced_ext_of_length Γ hval γ hγ (Nat.card Γ.V)
    obtain ⟨x, p₁, p₂, q₂, hsplit, h2⟩ := exists_loop_decomp_of_card_le π (by omega)
    have hred' : SerreGraph.Path.IsReduced Γ (γ.comp (p₁.comp p₂)) := by
      have htot : γ.comp π = (γ.comp (p₁.comp p₂)).comp q₂ := by
        rw [hsplit, ← Quiver.Path.comp_assoc]
      rw [htot] at hred; exact hred.of_comp_left Γ
    exact ⟨p₁.length + p₂.length, x, p₁, p₂, rfl, h2, hred'⟩
  obtain ⟨x, π₁, π₂, hlen, h2, hred⟩ := Nat.find_spec hex
  exact ⟨x, π₁, π₂, h2, hred, fun y ρ₁ ρ₂ hρ₂ hρred =>
    hlen ▸ Nat.find_min' hex ⟨y, ρ₁, ρ₂, rfl, hρ₂, hρred⟩⟩
private lemma exists_nontrivial_isReduced_loop_ext (Γ : SerreGraph) [Finite Γ.V]
    (hval : ∀ v : Γ.V, ∃ e₁ e₂ : Γ.E, Γ.src e₁ = v ∧ Γ.src e₂ = v ∧ e₁ ≠ e₂)
    {u₀ u : Γ.V} (γ : Γ.Path u₀ u) (hγ : SerreGraph.Path.IsReduced Γ γ) :
    ∃ p : Γ.Path u u, 1 ≤ p.length ∧ SerreGraph.Path.IsReduced Γ (γ.comp p) := by
  obtain ⟨x, π₁, π₂, h2, hred, hmin⟩ := exists_min_selfIntersecting_ext Γ hval γ hγ
  refine ⟨(π₁.comp π₂).comp π₁.reverse, ?_, ?_⟩
  · simp only [Quiver.Path.length_comp, path_length_reverse]; omega
  · rw [← Quiver.Path.comp_assoc, SerreGraph.Path.isReduced_comp_iff]
    refine ⟨hred,
      (SerreGraph.Path.isReduced_reverse Γ π₁).mpr ((hred.of_comp_right Γ).of_comp_left Γ), ?_⟩
    intro e he f hf hfeq
    cases π₁ with
    | nil => simp at hf
    | @cons y _ π₁' d =>
      rw [Quiver.Path.reverse, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_toPath,
        SerreGraph.reverse_val] at hf
      have hf' : f = Γ.rev d.1 := (by simpa using hf : Γ.rev d.1 = f).symm
      cases π₂ with
      | nil => simp at h2
      | @cons z _ π₂' c =>
        rw [Quiver.Path.comp_cons, Quiver.Path.comp_cons, SerreGraph.Path.darts_cons,
          List.getLast?_append_of_ne_nil _ (by simp)] at he
        have he' : e = c.1 := (by simpa using he : c.1 = e).symm
        have hdc : d.1 = c.1 := Γ.rev_injective (hf'.symm.trans (hfeq.trans (congrArg Γ.rev he')))
        have hyz : y = z := d.2.1.symm.trans ((congrArg Γ.src hdc).trans c.2.1)
        rcases hyz with rfl; rcases (Subtype.ext hdc : d = c) with rfl
        let ρ₂ : Γ.Path y y := d.toPath.comp π₂'
        have hρred : SerreGraph.Path.IsReduced Γ (γ.comp (π₁'.comp ρ₂)) := by
          have hsub : γ.comp ((π₁'.cons d).comp (π₂'.cons d)) = (γ.comp (π₁'.comp ρ₂)).cons d := by
            simp [ρ₂, ← Quiver.Path.comp_toPath_eq_cons, Quiver.Path.comp_assoc]
          rw [hsub] at hred; exact hred.of_cons Γ
        have hle := hmin y π₁' ρ₂ (by simp [ρ₂]) hρred
        simp only [ρ₂, Quiver.Path.length_comp, Quiver.Path.length_toPath,
          Quiver.Path.length_cons] at hle; omega

/-- **Lemma A.1 (`\label{lem:continue path}`)**: Let `Γ` be a finite connected Serre graph in
which every vertex has outgoing valence at least `2`. Then every reduced path `γ` in `Γ` can be
continued without backtracking to reach any target vertex `w`. -/
theorem exists_isReduced_path_prefix (Γ : SerreGraph) [Finite Γ.V] (hconn : Γ.Connected)
    (hval : ∀ v : Γ.V, ∃ e₁ e₂ : Γ.E, Γ.src e₁ = v ∧ Γ.src e₂ = v ∧ e₁ ≠ e₂)
    {u₀ u : Γ.V} (γ : Γ.Path u₀ u) (hγ : SerreGraph.Path.IsReduced Γ γ) (w : Γ.V) :
    ∃ π : Γ.Path u w, SerreGraph.Path.IsReduced Γ (γ.comp π) := by
  let T : Set Γ.V := {v | ∃ π : Γ.Path u v, SerreGraph.Path.IsReduced Γ (γ.comp π)}
  have hu : u ∈ T := ⟨.nil, by simpa using hγ⟩
  by_contra hw
  obtain ⟨p⟩ := ((SerreGraph.preconnected_iff Γ).mp ((SerreGraph.connected_iff Γ).mp hconn).2) u w
  obtain ⟨v', hv', v, hv, e, _, _, _⟩ :=
    Quiver.Path.exists_mem_notMem_hom_path_path_of_notMem_mem p T hu hw
  obtain ⟨lam, hlam_len, hlam_red⟩ := exists_nontrivial_isReduced_loop_ext Γ hval γ hγ
  obtain ⟨π, hπ_len, hπ_red⟩ : ∃ π : Γ.Path u v',
      1 ≤ π.length ∧ SerreGraph.Path.IsReduced Γ (γ.comp π) := by
    by_cases hv'u : v' = u
    · subst hv'u; exact ⟨lam, hlam_len, hlam_red⟩
    · obtain ⟨π₀, hπ₀⟩ := hv'
      refine ⟨π₀, ?_, hπ₀⟩
      cases π₀ with
      | nil => exact absurd rfl hv'u
      | cons _ _ => simp
  cases π with
  | nil => simp at hπ_len
  | @cons x _ q f =>
    apply hv
    refine ⟨(q.cons f).cons e, ?_⟩
    rw [Quiver.Path.comp_cons, Quiver.Path.comp_cons, SerreGraph.Path.isReduced_cons_cons]
    refine ⟨hπ_red, ?_⟩
    intro hef
    have hxv : x = v :=
      f.2.1.symm.trans ((Γ.tgt_rev f.1).symm.trans ((congrArg Γ.tgt hef.symm).trans e.2.2))
    subst hxv
    rw [Quiver.Path.comp_cons] at hπ_red
    exact hv ⟨q, hπ_red.of_cons Γ⟩

end ContinuePath

/-! ### Theorem A.2 and Lemma 3.5: Existence of Killer Words -/

section KillerWord

/-- A *killer word* for a subgroup `G ≤ FreeGroup α` is a non-identity element `w` whose reduced
word does not occur as a contiguous subword (`List.IsInfix`) of `g.toWord` for any `g ∈ G`. -/
def IsKillerWord {α : Type*} [DecidableEq α] (G : Subgroup (FreeGroup α)) (w : FreeGroup α) :
    Prop :=
  w ≠ 1 ∧ ∀ g ∈ G, ¬ (w.toWord <:+: g.toWord)

/-- Definitional characterization of `IsKillerWord`. -/
@[simp] theorem isKillerWord_iff {α : Type*} [DecidableEq α] {G : Subgroup (FreeGroup α)}
    {w : FreeGroup α} : IsKillerWord G w ↔ w ≠ 1 ∧ ∀ g ∈ G, ¬ (w.toWord <:+: g.toWord) :=
  Iff.rfl
private def HasFullOut {α : Type*} (S : StallingsGraph α) (v : S.graph.V) : Prop :=
  ∀ l : α × Bool, ∃ e : S.graph.E, S.graph.src e = v ∧ S.label e = l
private def InCoreCycle {α : Type*} (S : StallingsGraph α) (v : S.graph.V) : Prop :=
  ∃ c : S.graph.Path v v, SerreGraph.Path.IsReduced S.graph (c.comp c) ∧ 1 ≤ c.length
private lemma exists_cyclicallyReduced_decomp (Γ : SerreGraph) :
    ∀ (n : ℕ) {v : Γ.V} (p : Γ.Path v v),
      p.length = n → SerreGraph.Path.IsReduced Γ p → 1 ≤ p.length →
      ∃ (x : Γ.V) (u₁ : Γ.Path v x) (u₂ : Γ.Path x v) (c : Γ.Path x x),
        p = u₁.comp u₂ ∧ SerreGraph.Path.IsReduced Γ (c.comp c) ∧ 1 ≤ c.length := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v p hlen hred hpos
    by_cases hcyc : SerreGraph.Path.IsReduced Γ (p.comp p)
    · exact ⟨v, .nil, p, p, by simp, hcyc, hpos⟩
    · rw [SerreGraph.Path.isReduced_comp_iff] at hcyc; push Not at hcyc
      obtain ⟨e, he, f, hf, hfeq⟩ := hcyc hred hred
      obtain ⟨w, f_hom, q₀, hp₀⟩ := path_exists_head_of_length_pos p hpos
      rw [hp₀, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_toPath] at hf
      have hf1 : f = f_hom.1 := (by simpa using hf : f_hom.1 = f).symm
      cases q₀ with
      | nil =>
        rw [Quiver.Path.comp_nil] at hp₀; subst hp₀
        simp only [SerreGraph.Path.darts_toPath, List.getLast?_singleton, Option.mem_def,
          Option.some.injEq] at he
        exact absurd (hf1.symm.trans (hfeq.trans (congrArg Γ.rev he.symm))).symm (Γ.rev_ne f_hom.1)
      | @cons y _ q e_hom =>
        have hp_eq : p = (f_hom.toPath.comp q).cons e_hom := by rw [hp₀, Quiver.Path.comp_cons]
        rw [hp_eq, SerreGraph.Path.darts_cons, List.getLast?_append_of_ne_nil _ (by simp)] at he
        have he1 : e = e_hom.1 := (by simpa using he : e_hom.1 = e).symm
        have hrev_eq : f_hom.1 = Γ.rev e_hom.1 := hf1.symm.trans (hfeq.trans (congrArg Γ.rev he1))
        have hwy : w = y :=
          f_hom.2.2.symm.trans
            ((congrArg Γ.tgt hrev_eq).trans ((Γ.tgt_rev e_hom.1).trans e_hom.2.1))
        subst hwy
        have hq_pos : 1 ≤ q.length := by
          cases q with
          | nil =>
            rw [Quiver.Path.comp_nil, ← Quiver.Path.comp_toPath_eq_cons] at hp_eq
            rw [hp_eq, SerreGraph.Path.isReduced_iff_isChain, SerreGraph.Path.darts_comp,
              SerreGraph.Path.darts_toPath, SerreGraph.Path.darts_toPath] at hred
            simp [hrev_eq] at hred
          | cons _ _ => simp
        have hq_red : SerreGraph.Path.IsReduced Γ q := by
          rw [hp_eq] at hred; exact (hred.of_cons Γ).of_comp_right Γ
        have hq_lt : q.length < n := by
          rw [← hlen, hp_eq, Quiver.Path.length_cons, Quiver.Path.length_comp,
            Quiver.Path.length_toPath]; omega
        obtain ⟨x, u₁, u₂, c, hq_split, hc_red, hc_pos⟩ := ih q.length hq_lt q rfl hq_red hq_pos
        refine ⟨x, f_hom.toPath.comp u₁, u₂.cons e_hom, c, ?_, hc_red, hc_pos⟩
        rw [hp_eq, hq_split, Quiver.Path.comp_cons, Quiver.Path.comp_assoc]
private lemma exists_inCoreCycle {α : Type*} {G : Subgroup (FreeGroup α)}
    (hGne : G ≠ ⊥) {S : StallingsGraph α} (hsub : S.subgroup S.base = G) :
    ∃ v : S.graph.V, InCoreCycle S v := by
  rw [Subgroup.ne_bot_iff_exists_ne_one] at hGne
  obtain ⟨⟨g, hgG⟩, hg1⟩ := hGne
  have hg1' : g ≠ 1 := fun h => hg1 (Subtype.ext h)
  rw [← hsub, S.mem_subgroup_iff_exists_reduced_path] at hgG
  obtain ⟨p, hpred, hpread⟩ := hgG
  have hppos : 1 ≤ p.length := by
    cases p with
    | nil => rw [S.read_nil] at hpread; exact absurd hpread.symm hg1'
    | cons _ _ => simp
  obtain ⟨x, _, _, c, _, hc_red, hc_pos⟩ :=
    exists_cyclicallyReduced_decomp S.graph p.length p rfl hpred hppos
  exact ⟨x, c, hc_red, hc_pos⟩
private lemma isReduced_three_copies {Γ : SerreGraph} {v : Γ.V} {c : Γ.Path v v}
    (hc : SerreGraph.Path.IsReduced Γ (c.comp c)) :
    SerreGraph.Path.IsReduced Γ (c.comp (c.comp c)) := by
  have hc_orig := hc
  have hc1 : SerreGraph.Path.IsReduced Γ c := hc.of_comp_left Γ
  rw [SerreGraph.Path.isReduced_comp_iff] at hc ⊢
  refine ⟨hc1, hc_orig, fun e he f hf => ?_⟩
  rw [SerreGraph.Path.darts_comp] at hf
  cases hcd : SerreGraph.Path.darts Γ c with
  | nil => simp [hcd] at he
  | cons a l =>
    rw [hcd, List.cons_append, List.head?_cons, Option.mem_def, Option.some.injEq] at hf
    subst hf; exact hc.2.2 e he a (by rw [hcd]; simp)
private lemma inCoreCycle_of_rot_cons {α : Type*} {S : StallingsGraph α} {v y : S.graph.V}
    {c₁ : S.graph.Path v y} {f : Quiver.Hom y v}
    (hc : SerreGraph.Path.IsReduced S.graph ((c₁.cons f).comp (c₁.cons f))) : InCoreCycle S y := by
  refine ⟨f.toPath.comp c₁, ?_, by simp⟩
  have h3 := isReduced_three_copies hc
  have hsub : (c₁.cons f).comp ((c₁.cons f).comp (c₁.cons f)) =
      c₁.comp (((f.toPath.comp c₁).comp (f.toPath.comp c₁)).cons f) := by
    simp only [← Quiver.Path.comp_toPath_eq_cons, Quiver.Path.comp_assoc]
  rw [hsub] at h3; exact (h3.of_cons S.graph).of_comp_right S.graph
private lemma inCoreCycle_of_rot_head {α : Type*} {S : StallingsGraph α} {v z : S.graph.V}
    {g : Quiver.Hom v z} {c₂ : S.graph.Path z v}
    (hc : SerreGraph.Path.IsReduced S.graph ((g.toPath.comp c₂).comp (g.toPath.comp c₂))) :
    InCoreCycle S z := by
  refine ⟨c₂.comp g.toPath, ?_, by simp⟩
  have h3 := isReduced_three_copies hc
  have hsub : (g.toPath.comp c₂).comp ((g.toPath.comp c₂).comp (g.toPath.comp c₂)) =
      g.toPath.comp (((c₂.comp g.toPath).comp (c₂.comp g.toPath)).comp c₂) := by
    simp only [Quiver.Path.comp_assoc]
  rw [hsub] at h3; exact (h3.of_comp_right S.graph).of_comp_left S.graph
private lemma inCoreCycle_two_outgoing {α : Type*} (S : StallingsGraph α) {v : S.graph.V}
    (hv : InCoreCycle S v) :
    ∃ e₁ e₂ : S.graph.E, S.graph.src e₁ = v ∧ InCoreCycle S (S.graph.tgt e₁) ∧
      S.graph.src e₂ = v ∧ InCoreCycle S (S.graph.tgt e₂) ∧ e₁ ≠ e₂ := by
  obtain ⟨c, hc_red, hc_pos⟩ := hv
  obtain ⟨y, c₁, f, rfl⟩ := path_exists_last_of_length_pos c hc_pos
  obtain ⟨z, g, c₂, hc₂⟩ := path_exists_head_of_length_pos (c₁.cons f) hc_pos
  have hy : InCoreCycle S (S.graph.tgt (S.graph.rev f.1)) := by
    rw [S.graph.tgt_rev, f.2.1]; exact inCoreCycle_of_rot_cons hc_red
  have hz : InCoreCycle S (S.graph.tgt g.1) := by
    rw [g.2.2]; exact inCoreCycle_of_rot_head (hc₂ ▸ hc_red)
  refine ⟨S.graph.rev f.1, g.1, (S.graph.src_rev f.1).trans f.2.2, hy, g.2.1, hz, ?_⟩
  have hred' : SerreGraph.Path.IsReduced S.graph ((c₁.cons f).comp (g.toPath.comp c₂)) := by
    nth_rewrite 2 [hc₂] at hc_red; exact hc_red
  rw [SerreGraph.Path.isReduced_comp_iff] at hred'
  exact (hred'.2.2 f.1 (by simp) g.1
    (by rw [SerreGraph.Path.darts_comp, SerreGraph.Path.darts_toPath]; simp)).symm
private lemma exists_anchored_cycle_suffix {α : Type*} (S : StallingsGraph α) :
    ∀ (n : ℕ) {v x : S.graph.V} (p : S.graph.Path v x),
      p.length = n → InCoreCycle S v → SerreGraph.Path.IsReduced S.graph p →
      ∃ (y : S.graph.V) (r : S.graph.Path v y) (q : S.graph.Path y x) (c : S.graph.Path y y),
        p = r.comp q ∧ SerreGraph.Path.IsReduced S.graph (c.comp c) ∧ 1 ≤ c.length ∧
        SerreGraph.Path.IsReduced S.graph (q.reverse.comp (c.comp q)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v x p hlen hv hp
    cases p with
    | nil =>
      obtain ⟨c, hc_red, hc_pos⟩ := hv
      exact ⟨v, .nil, .nil, c, rfl, hc_red, hc_pos, by simpa using hc_red.of_comp_left S.graph⟩
    | @cons w _ p₀ e =>
      obtain ⟨z, f, q, hpq⟩ := path_exists_head_of_length_pos (p₀.cons e) (by simp)
      rw [hpq] at hlen hp ⊢
      obtain ⟨c, hc_red, hc_pos⟩ := hv
      have hrec : ∀ (hz_in : InCoreCycle S z),
          ∃ (y : S.graph.V) (r : S.graph.Path v y) (q' : S.graph.Path y x) (c' : S.graph.Path y y),
            f.toPath.comp q = r.comp q' ∧ SerreGraph.Path.IsReduced S.graph (c'.comp c') ∧
            1 ≤ c'.length ∧ SerreGraph.Path.IsReduced S.graph (q'.reverse.comp (c'.comp q')) := by
        intro hz_in
        obtain ⟨y, r, q', c', hrq', hc'_red, hc'_pos, hq'_red⟩ :=
          ih q.length (by rw [← hlen, Quiver.Path.length_comp, Quiver.Path.length_toPath]; omega)
            q rfl hz_in (hp.of_comp_right S.graph)
        exact ⟨y, f.toPath.comp r, q', c', by rw [hrq', Quiver.Path.comp_assoc],
          hc'_red, hc'_pos, hq'_red⟩
      by_cases hhead : f.1 ∈ (SerreGraph.Path.darts S.graph c).head?
      · obtain ⟨z', f', c_rest, hc_eq⟩ := path_exists_head_of_length_pos c hc_pos
        rw [hc_eq, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_toPath] at hhead
        have hff' : f.1 = f'.1 := (by simpa using hhead : f'.1 = f.1).symm
        have hzz' : z = z' := f.2.2.symm.trans ((congrArg S.graph.tgt hff').trans f'.2.2)
        subst hzz'
        exact hrec (inCoreCycle_of_rot_head (hc_eq ▸ hc_red))
      · by_cases hlast : S.graph.rev f.1 ∈ (SerreGraph.Path.darts S.graph c).getLast?
        · obtain ⟨z', c_rest, f', hc_eq⟩ := path_exists_last_of_length_pos c hc_pos
          subst hc_eq
          rw [SerreGraph.Path.darts_cons] at hlast
          have hff' : S.graph.rev f.1 = f'.1 :=
            (by simpa using hlast : f'.1 = S.graph.rev f.1).symm
          have hzz' : z = z' := f.2.2.symm.trans
            ((S.graph.src_rev f.1).symm.trans ((congrArg S.graph.src hff').trans f'.2.1))
          subst hzz'
          exact hrec (inCoreCycle_of_rot_cons hc_red)
        · refine ⟨v, .nil, f.toPath.comp q, c, by simp, hc_red, hc_pos, ?_⟩
          rw [Quiver.Path.reverse_comp, Quiver.Path.reverse_toPath, Quiver.Path.comp_assoc,
            SerreGraph.Path.isReduced_comp_iff]
          refine ⟨(SerreGraph.Path.isReduced_reverse S.graph q).mpr (hp.of_comp_right S.graph),
            ?_, ?_⟩
          · rw [SerreGraph.Path.isReduced_comp_iff]
            refine ⟨(SerreGraph.Path.isReduced_reverse S.graph f.toPath).mpr
              (SerreGraph.Path.isReduced_toPath S.graph f), ?_, ?_⟩
            · rw [SerreGraph.Path.isReduced_comp_iff]
              refine ⟨hc_red.of_comp_left S.graph, hp, ?_⟩
              intro d₁ hd₁ d₂ hd₂ hd_eq
              rw [SerreGraph.Path.darts_comp, SerreGraph.Path.darts_toPath] at hd₂
              have hd₂' : d₂ = f.1 := (by simpa using hd₂ : f.1 = d₂).symm
              have hd₁_eq : d₁ = S.graph.rev f.1 :=
                S.graph.rev_injective (hd_eq.symm.trans (hd₂'.trans (S.graph.rev_rev f.1).symm))
              exact hlast (hd₁_eq ▸ hd₁)
            · intro d₁ hd₁ d₂ hd₂ hd_eq
              rw [SerreGraph.Path.darts_toPath, SerreGraph.reverse_val] at hd₁
              have hd₁' : d₁ = S.graph.rev f.1 := (by simpa using hd₁ : S.graph.rev f.1 = d₁).symm
              rw [SerreGraph.Path.darts_comp, List.head?_append_of_ne_nil _ (by
                cases c with
                | nil => simp at hc_pos
                | cons _ _ => rw [SerreGraph.Path.darts_cons]; simp)] at hd₂
              exact hhead ((hd_eq.trans ((congrArg S.graph.rev hd₁').trans
                (S.graph.rev_rev f.1))) ▸ hd₂)
          · intro d₁ hd₁ d₂ hd₂ hd_eq
            rw [SerreGraph.Path.darts_comp, List.head?_append_of_ne_nil _ (by simp),
              SerreGraph.Path.darts_toPath, SerreGraph.reverse_val, List.head?_singleton,
              Option.mem_def, Option.some.injEq] at hd₂
            rw [SerreGraph.Path.darts_reverse] at hd₁
            cases hqdarts : SerreGraph.Path.darts S.graph q with
            | nil => simp [hqdarts] at hd₁
            | cons a l =>
              rw [hqdarts, List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
                List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
                Option.mem_def, Option.some.injEq] at hd₁
              rw [SerreGraph.Path.isReduced_comp_iff] at hp
              exact hp.2.2 f.1 (by simp) a (by simp [hqdarts])
                (by rw [hd₂, hd_eq, ← hd₁, S.graph.rev_rev])
private lemma inCoreCycle_of_mem_reduced_path {α : Type*} (S : StallingsGraph α)
    {v x w : S.graph.V} (hv : InCoreCycle S v) (hw : InCoreCycle S w)
    (p₁ : S.graph.Path v x) (p₂ : S.graph.Path x w)
    (hred : SerreGraph.Path.IsReduced S.graph (p₁.comp p₂)) : InCoreCycle S x := by
  obtain ⟨y₁, r₁, q₁, c₁, hp₁, hc₁_red, hc₁_pos, hq₁_red⟩ :=
    exists_anchored_cycle_suffix S p₁.length p₁ rfl hv (hred.of_comp_left S.graph)
  obtain ⟨y₂, r₂, q₂, c₂, hp₂, hc₂_red, hc₂_pos, hq₂_red⟩ :=
    exists_anchored_cycle_suffix S p₂.reverse.length p₂.reverse rfl hw
      ((SerreGraph.Path.isReduced_reverse S.graph p₂).mpr (hred.of_comp_right S.graph))
  have hq₁q₂_red : SerreGraph.Path.IsReduced S.graph (q₁.comp q₂.reverse) := by
    have hp₂' : p₂ = q₂.reverse.comp r₂.reverse := by simpa using congrArg Quiver.Path.reverse hp₂
    have hsub : p₁.comp p₂ = r₁.comp ((q₁.comp q₂.reverse).comp r₂.reverse) := by
      rw [hp₁, hp₂', Quiver.Path.comp_assoc, Quiver.Path.comp_assoc]
    rw [hsub] at hred; exact (hred.of_comp_right S.graph).of_comp_left S.graph
  cases q₁ with
  | nil => exact ⟨c₁, hc₁_red, hc₁_pos⟩
  | @cons z₁ _ q₁' e₁ =>
    cases q₂ with
    | nil => exact ⟨c₂, hc₂_red, hc₂_pos⟩
    | @cons z₂ _ q₂' e₂ =>
      let A : S.graph.Path x x := (q₁'.cons e₁).reverse.comp (c₁.comp (q₁'.cons e₁))
      let B : S.graph.Path x x := (q₂'.cons e₂).reverse.comp (c₂.comp (q₂'.cons e₂))
      have he₁e₂ : e₁.1 ≠ e₂.1 := by
        rw [SerreGraph.Path.isReduced_comp_iff] at hq₁q₂_red
        have hne := hq₁q₂_red.2.2 e₁.1 (by simp) (S.graph.rev e₂.1) (by
          rw [Quiver.Path.reverse, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_toPath,
            SerreGraph.reverse_val]; simp)
        exact fun h => hne (by simp [h])
      have hjoin : ∀ {X Y : S.graph.Path x x} {a b : S.graph.E},
          SerreGraph.Path.IsReduced S.graph X → SerreGraph.Path.IsReduced S.graph Y →
          (SerreGraph.Path.darts S.graph X).getLast? = some a →
          (SerreGraph.Path.darts S.graph Y).head? = some (S.graph.rev b) →
          a ≠ b → SerreGraph.Path.IsReduced S.graph (X.comp Y) := by
        intro X Y a b hX hY hlast hhead hab
        rw [SerreGraph.Path.isReduced_comp_iff]; refine ⟨hX, hY, fun d₁ hd₁ d₂ hd₂ hd_eq => ?_⟩
        rw [hlast, Option.mem_def, Option.some.injEq] at hd₁
        rw [hhead, Option.mem_def, Option.some.injEq] at hd₂
        subst hd₁ hd₂; exact hab (S.graph.rev_injective hd_eq.symm)
      have hlast_loop : ∀ {y z : S.graph.V} (c : S.graph.Path y y) (q' : S.graph.Path y z)
          (e : Quiver.Hom z x),
          (SerreGraph.Path.darts S.graph ((q'.cons e).reverse.comp (c.comp (q'.cons e)))).getLast? =
            some e.1 := by
        intro _ _ c q' e
        rw [SerreGraph.Path.darts_comp, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_cons,
          ← List.append_assoc, ← List.append_assoc, List.getLast?_append_of_ne_nil _ (by simp),
          List.getLast?_singleton]
      have hAB := hjoin hq₁_red hq₂_red (hlast_loop c₁ q₁' e₁) (by simp [Quiver.Path.reverse]) he₁e₂
      have hBA :=
        hjoin hq₂_red hq₁_red (hlast_loop c₂ q₂' e₂) (by simp [Quiver.Path.reverse]) he₁e₂.symm
      refine ⟨A.comp B, ?_, by simp [A, B]⟩
      rw [SerreGraph.Path.isReduced_comp_iff]; refine ⟨hAB, hAB, fun d₁ hd₁ d₂ hd₂ hd_eq => ?_⟩
      rw [SerreGraph.Path.isReduced_comp_iff] at hBA; apply hBA.2.2 d₁ _ d₂ _ hd_eq
      · rwa [SerreGraph.Path.darts_comp, List.getLast?_append_of_ne_nil _ (by simp [B])] at hd₁
      · rwa [SerreGraph.Path.darts_comp, List.head?_append_of_ne_nil _ (by simp [A])] at hd₂
private def coreCycleGraph {α : Type*} (S : StallingsGraph α) (v₀ : S.graph.V)
    (hv₀ : InCoreCycle S v₀) : StallingsGraph α where
  graph := {
    V := {v : S.graph.V // InCoreCycle S v}
    E := {e : S.graph.E // InCoreCycle S (S.graph.src e) ∧ InCoreCycle S (S.graph.tgt e)}
    src := fun e => ⟨S.graph.src e.1, e.2.1⟩
    rev := fun e => ⟨S.graph.rev e.1,
      by simpa only [S.graph.src_rev] using e.2.2, by simpa only [S.graph.tgt_rev] using e.2.1⟩
    rev_rev := fun e => Subtype.ext (S.graph.rev_rev e.1)
    rev_ne := fun e h => S.graph.rev_ne e.1 (congrArg Subtype.val h) }
  base := ⟨v₀, hv₀⟩
  label := fun e => S.label e.1
  label_rev := fun e => S.label_rev e.1
private lemma coreCycleGraph_isFolded {α : Type*} {S : StallingsGraph α} (hS : S.IsFolded)
    (v₀ : S.graph.V) (hv₀ : InCoreCycle S v₀) : (coreCycleGraph S v₀ hv₀).IsFolded := by
  rw [(coreCycleGraph S v₀ hv₀).isFolded_def]
  intro e f hsrc hlab
  exact Subtype.ext ((S.isFolded_def.mp hS) e.1 f.1 (congrArg Subtype.val hsrc) hlab)
private lemma exists_coreCyclePath_word_eq {α : Type*} {S : StallingsGraph α}
    {v₀ : S.graph.V} {hv₀ : InCoreCycle S v₀} {a b : S.graph.V} (q : S.graph.Path a b)
    (ha : InCoreCycle S a) (hb : InCoreCycle S b) (hred : SerreGraph.Path.IsReduced S.graph q) :
    ∃ q₀ : (coreCycleGraph S v₀ hv₀).graph.Path ⟨a, ha⟩ ⟨b, hb⟩,
      S.word q = (coreCycleGraph S v₀ hv₀).word q₀ := by
  suffices h : ∀ {u w : S.graph.V} (p : S.graph.Path u w)
      (hu : InCoreCycle S u) (hw : InCoreCycle S w), SerreGraph.Path.IsReduced S.graph p →
      ∃ p₀ : (coreCycleGraph S v₀ hv₀).graph.Path ⟨u, hu⟩ ⟨w, hw⟩,
        S.word p = (coreCycleGraph S v₀ hv₀).word p₀ from h q ha hb hred
  intro u w p
  induction p with
  | nil =>
    intro _ _ _
    exact ⟨.nil, (S.word_nil _).trans ((coreCycleGraph S v₀ hv₀).word_nil _).symm⟩
  | @cons y w p e ih =>
    intro hu hw hp
    have hy : InCoreCycle S y := inCoreCycle_of_mem_reduced_path S hu hw p e.toPath
      (by simpa [Quiver.Path.comp_toPath_eq_cons] using hp)
    obtain ⟨p₀, hp₀⟩ := ih hu hy (hp.of_cons S.graph)
    let e₀ : (coreCycleGraph S v₀ hv₀).graph.E := ⟨e.1, ⟨e.2.1.symm ▸ hy, e.2.2.symm ▸ hw⟩⟩
    let f₀ : @Quiver.Hom _ (coreCycleGraph S v₀ hv₀).graph.toQuiver ⟨y, hy⟩ ⟨w, hw⟩ :=
      ⟨e₀, Subtype.ext e.2.1, Subtype.ext e.2.2⟩
    refine ⟨p₀.cons f₀, ?_⟩
    have h1 : (coreCycleGraph S v₀ hv₀).word (p₀.cons f₀) =
        (coreCycleGraph S v₀ hv₀).word p₀ ++ [(coreCycleGraph S v₀ hv₀).label f₀.1] :=
      (coreCycleGraph S v₀ hv₀).word_cons p₀ f₀
    exact (S.word_cons p e).trans ((congrArg (· ++ [S.label e.1]) hp₀).trans h1.symm)
private lemma coreCycleGraph_connected {α : Type*} {S : StallingsGraph α}
    (hconn : S.graph.Connected) (v₀ : S.graph.V) (hv₀ : InCoreCycle S v₀) :
    (coreCycleGraph S v₀ hv₀).graph.Connected := by
  rw [SerreGraph.connected_iff]
  refine ⟨⟨(coreCycleGraph S v₀ hv₀).base⟩, ?_⟩
  rw [SerreGraph.preconnected_iff]; intro a b
  obtain ⟨p₀⟩ := ((SerreGraph.preconnected_iff S.graph).mp
    ((SerreGraph.connected_iff S.graph).mp hconn).2) a.1 b.1
  obtain ⟨p, hp, _⟩ := S.exists_reduced_path_read_eq p₀
  exact ⟨(exists_coreCyclePath_word_eq p a.2 b.2 hp).choose⟩
private lemma even_card_of_fixedPointFree_invol :
    ∀ (n : ℕ) {β : Type*} [Fintype β] (f : β → β),
      Fintype.card β = n → Function.Involutive f → (∀ x, f x ≠ x) → Even (Fintype.card β) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro β _ f hcard hinv hfp; classical
    by_cases hemp : IsEmpty β
    · simp
    · rw [not_isEmpty_iff] at hemp; obtain ⟨x₀⟩ := hemp
      let P : β → Prop := fun x => x ≠ x₀ ∧ x ≠ f x₀
      have hf_inj : Function.Injective f := hinv.injective
      let f' : {x : β // P x} → {x : β // P x} := fun x =>
        ⟨f x.1, fun h1 => x.2.2 (hf_inj (h1.trans (hinv x₀).symm)), fun h2 => x.2.1 (hf_inj h2)⟩
      have hcard_pair : Fintype.card {x : β // ¬ P x} = 2 := by
        let eqv : Bool ≃ {x : β // ¬ P x} := {
          toFun := fun b => if b then ⟨x₀, by simp [P]⟩ else ⟨f x₀, by simp [P]⟩
          invFun := fun x => decide (x.1 = x₀)
          left_inv := fun b => by cases b <;> simp [hfp x₀]
          right_inv := fun ⟨x, hx⟩ => by
            simp only [P, not_and_or, ne_eq, not_not] at hx
            rcases hx with h | h <;> simp [h, hfp x₀] }
        rw [← Fintype.card_congr eqv, Fintype.card_bool]
      have hsplit : Fintype.card {x : β // P x} + Fintype.card {x : β // ¬ P x} =
          Fintype.card β := by
        rw [Fintype.card_subtype_compl]; have := Fintype.card_subtype_le P; omega
      have hev' : Even (Fintype.card {x : β // P x}) :=
        ih (Fintype.card {x : β // P x}) (by omega) f' rfl
          (fun x => Subtype.ext (hinv x.1)) (fun x h => hfp x.1 (congrArg Subtype.val h))
      rcases hev' with ⟨k, hk⟩; exact ⟨k + 1, by omega⟩
private lemma exists_inCoreCycle_not_hasFullOut {α : Type*} [Finite α]
    {G : Subgroup (FreeGroup α)} (hinf : G.index = 0)
    {S : StallingsGraph α} [Finite S.graph.V] [Finite S.graph.E]
    (hfold : S.IsFolded) (hcore : S.graph.IsCore S.base) (hconn : S.graph.Connected)
    (hsub : S.subgroup S.base = G) (v₀ : S.graph.V) (hv₀ : InCoreCycle S v₀) :
    ∃ v : S.graph.V, InCoreCycle S v ∧ ¬ HasFullOut S v := by
  classical
  have hfinα : Fintype α := Fintype.ofFinite α
  have hInfQuot : Infinite (FreeGroup α ⧸ G) := Subgroup.index_eq_zero_iff_infinite.mp hinf
  by_contra hall; push Not at hall
  by_cases hclosed : ∀ e : S.graph.E,
      InCoreCycle S (S.graph.src e) → InCoreCycle S (S.graph.tgt e)
  · have hletter : ∀ (l : α × Bool) (w : S.graph.V), InCoreCycle S w →
        ∃ (z : {v : S.graph.V // InCoreCycle S v}) (q : S.graph.Path w z.1),
          S.read q = FreeGroup.mk [l] := by
      intro l w hw; obtain ⟨e, hs, hl⟩ := hall w hw l
      let d : Quiver.Hom w (S.graph.tgt e) := ⟨e, hs, rfl⟩
      exact ⟨⟨S.graph.tgt e, hclosed e (hs.symm ▸ hw)⟩, d.toPath, by simp [S.read_toPath, d, hl]⟩
    have hstep : ∀ (g : FreeGroup α) (w : S.graph.V), InCoreCycle S w →
        ∃ (z : {v : S.graph.V // InCoreCycle S v}) (q : S.graph.Path w z.1), S.read q = g := by
      intro g
      induction g using FreeGroup.induction_on with
      | one => intro w hw; exact ⟨⟨w, hw⟩, .nil, S.read_nil w⟩
      | of a => exact hletter (a, true)
      | inv_of a _ =>
        intro w hw; obtain ⟨z, q, hq⟩ := hletter (a, false) w hw
        exact ⟨z, q, by simpa [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev] using hq⟩
      | mul x y ihx ihy =>
        intro w hw; obtain ⟨z₁, q₁, hqx⟩ := ihx w hw; obtain ⟨z₂, q₂, hqy⟩ := ihy z₁.1 z₁.2
        exact ⟨z₂, q₁.comp q₂, by simp [hqx, hqy]⟩
    let φ : FreeGroup α → {v : S.graph.V // InCoreCycle S v} := fun g => (hstep g v₀ hv₀).choose
    let ψ : FreeGroup α ⧸ S.subgroup v₀ → {v : S.graph.V // InCoreCycle S v} :=
      fun q => φ (Quotient.out q)⁻¹
    have hψ_inj : Function.Injective ψ := by
      intro q₁ q₂ heq
      obtain ⟨p₁, hr₁⟩ := (hstep (Quotient.out q₁)⁻¹ v₀ hv₀).choose_spec
      obtain ⟨p₂, hr₂⟩ := (hstep (Quotient.out q₂)⁻¹ v₀ hv₀).choose_spec
      have hmem : (Quotient.out q₁)⁻¹ * ((Quotient.out q₂)⁻¹)⁻¹ ∈ S.subgroup v₀ := by
        rw [← hr₁, ← hr₂]
        exact (hfold.eq_tgt_iff_read_mul_inv_mem S p₁ p₂).mp (congrArg Subtype.val heq)
      rw [inv_inv] at hmem
      have hmk : (QuotientGroup.mk (Quotient.out q₁) : FreeGroup α ⧸ S.subgroup v₀) =
          QuotientGroup.mk (Quotient.out q₂) := QuotientGroup.eq.mpr hmem
      simpa using hmk
    have hfinV₀ : Finite {v : S.graph.V // InCoreCycle S v} := Subtype.finite
    have hfinSub : Finite (FreeGroup α ⧸ S.subgroup v₀) := Finite.of_injective ψ hψ_inj
    obtain ⟨p₀⟩ := ((SerreGraph.preconnected_iff S.graph).mp
      ((SerreGraph.connected_iff S.graph).mp hconn).2) S.base v₀
    have hconj := S.subgroup_conj p₀; rw [hsub] at hconj
    let c := (S.read p₀)⁻¹
    have hconj_iff : ∀ x y : FreeGroup α,
        x⁻¹ * y ∈ S.subgroup v₀ ↔ (c⁻¹ * x * c)⁻¹ * (c⁻¹ * y * c) ∈ G := by
      intro x y; rw [hconj, Subgroup.mem_map]
      refine ⟨?_, fun h => ⟨(c⁻¹ * x * c)⁻¹ * (c⁻¹ * y * c), h, by simp [c, mul_assoc]⟩⟩
      rintro ⟨g, hg, hgx⟩
      have h1 : g = c⁻¹ * (x⁻¹ * y) * c := by rw [← hgx]; simp [c, mul_assoc]
      have h2 : (c⁻¹ * x * c)⁻¹ * (c⁻¹ * y * c) = c⁻¹ * (x⁻¹ * y) * c := by simp [mul_assoc]
      rwa [h2, ← h1]
    let eG : FreeGroup α ⧸ S.subgroup v₀ ≃ FreeGroup α ⧸ G := {
      toFun := Quotient.lift (fun x => (QuotientGroup.mk (c⁻¹ * x * c) : FreeGroup α ⧸ G))
        fun x y hxy =>
          QuotientGroup.eq.mpr ((hconj_iff x y).mp (QuotientGroup.leftRel_apply.mp hxy))
      invFun := Quotient.lift
        (fun x => (QuotientGroup.mk (c * x * c⁻¹) : FreeGroup α ⧸ S.subgroup v₀))
        fun x y hxy => QuotientGroup.eq.mpr ((hconj_iff (c * x * c⁻¹) (c * y * c⁻¹)).mpr
          (by simpa [mul_assoc] using QuotientGroup.leftRel_apply.mp hxy))
      left_inv := fun q => Quotient.inductionOn q fun x => by simp [Quotient.lift_mk, mul_assoc]
      right_inv := fun q => Quotient.inductionOn q fun x => by simp [Quotient.lift_mk, mul_assoc] }
    have hfinG : Finite (FreeGroup α ⧸ G) := Finite.of_equiv _ eG
    exact not_finite (FreeGroup α ⧸ G)
  · push Not at hclosed; obtain ⟨e_stem, hsrc_stem, htgt_stem⟩ := hclosed
    have huniq_stem : ∀ e : S.graph.E,
        InCoreCycle S (S.graph.src e) → ¬ InCoreCycle S (S.graph.tgt e) → e = e_stem := by
      suffices hpair : ∀ e₁ e₂ : S.graph.E,
          InCoreCycle S (S.graph.src e₁) → ¬ InCoreCycle S (S.graph.tgt e₁) →
          InCoreCycle S (S.graph.src e₂) → ¬ InCoreCycle S (S.graph.tgt e₂) → e₁ = e₂ from
        fun e hs ht => hpair e e_stem hs ht hsrc_stem htgt_stem
      intro e₁ e₂ hs₁ ht₁ hs₂ ht₂
      obtain ⟨p₁, hp₁_red, he₁_mem⟩ := ((SerreGraph.isCore_iff S.graph S.base).mp hcore).2 e₁
      obtain ⟨p₂, hp₂_red, he₂_mem⟩ := ((SerreGraph.isCore_iff S.graph S.base).mp hcore).2 e₂
      obtain ⟨q₁, r₁, hp₁_eq⟩ := SerreGraph.Path.exists_eq_cons_comp_of_mem_darts S.graph p₁ he₁_mem
      obtain ⟨q₂, r₂, hp₂_eq⟩ := SerreGraph.Path.exists_eq_cons_comp_of_mem_darts S.graph p₂ he₂_mem
      subst hp₁_eq hp₂_eq
      obtain ⟨m, hm_red, hm_read⟩ := S.exists_reduced_path_read_eq (r₁.comp r₂.reverse)
      by_cases hmlen : m.length = 0
      · have htgt_eq : S.graph.tgt e₁ = S.graph.tgt e₂ := m.eq_of_length_zero hmlen
        have hpair_not_red : ¬ SerreGraph.Path.IsReduced S.graph ((S.graph.dart e₁).toPath.comp
            ((Quiver.reverse (S.graph.dart e₂)).toPath.cast htgt_eq.symm rfl)) := fun h =>
          ht₁ (inCoreCycle_of_mem_reduced_path S hs₁ hs₂ (S.graph.dart e₁).toPath
            ((Quiver.reverse (S.graph.dart e₂)).toPath.cast htgt_eq.symm rfl) h)
        rw [SerreGraph.Path.isReduced_comp_iff] at hpair_not_red; push Not at hpair_not_red
        obtain ⟨d₁, hd₁, d₂, hd₂, hrev⟩ := hpair_not_red
          (SerreGraph.Path.isReduced_toPath S.graph _) (by simp)
        simp only [SerreGraph.Path.darts_toPath, List.getLast?_singleton, Option.mem_def,
          Option.some.injEq] at hd₁
        rw [SerreGraph.Path.darts_cast, SerreGraph.Path.darts_toPath,
          SerreGraph.reverse_val, SerreGraph.dart_val] at hd₂
        have hd₂' : d₂ = S.graph.rev e₂ := (by simpa using hd₂ : S.graph.rev e₂ = d₂).symm
        subst hd₁ hd₂'
        exact (S.graph.rev_injective (hrev.trans
          (congrArg S.graph.rev (SerreGraph.dart_val S.graph e₁)))).symm
      · have hno_start : ∀ {a₁ a₂ : S.graph.E},
            InCoreCycle S (S.graph.src a₁) → ¬ InCoreCycle S (S.graph.tgt a₁) →
            InCoreCycle S (S.graph.src a₂) → ¬ InCoreCycle S (S.graph.tgt a₂) →
            ∀ {qa₁ : S.graph.Path S.base (S.graph.src a₁)}
              {ra₁ : S.graph.Path (S.graph.tgt a₁) S.base}
              {qa₂ : S.graph.Path S.base (S.graph.src a₂)}
              {ra₂ : S.graph.Path (S.graph.tgt a₂) S.base},
              SerreGraph.Path.IsReduced S.graph ((qa₁.cons (S.graph.dart a₁)).comp ra₁) →
              SerreGraph.Path.IsReduced S.graph ((qa₂.cons (S.graph.dart a₂)).comp ra₂) →
              ∀ (p_mid : S.graph.Path (S.graph.tgt a₁) (S.graph.tgt a₂)),
                SerreGraph.Path.IsReduced S.graph p_mid →
                S.read p_mid = S.read (ra₁.comp ra₂.reverse) →
                S.graph.rev a₁ ∉ (SerreGraph.Path.darts S.graph p_mid).head? := by
          intro a₁ a₂ hsa₁ hta₁ hsa₂ hta₂ qa₁ ra₁ qa₂ ra₂ hpa₁ hpa₂ p_mid hpmid_red hpmid_read hhead
          obtain ⟨z, f, p_mid', hp_mid_eq⟩ :=
            path_exists_head_of_length_pos p_mid (length_pos_of_mem_darts_head? p_mid hhead)
          rw [hp_mid_eq, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_toPath] at hhead
          have hf_eq : f.1 = S.graph.rev a₁ := by simpa using hhead
          have hza₁ : z = S.graph.src a₁ :=
            f.2.2.symm.trans ((congrArg S.graph.tgt hf_eq).trans (S.graph.tgt_rev a₁))
          subst hza₁
          have hf_hom : f = Quiver.reverse (S.graph.dart a₁) := Subtype.ext (by simp [hf_eq])
          subst hf_hom
          obtain ⟨u, hu_red, hu_read⟩ := S.exists_reduced_path_read_eq (p_mid'.comp ra₂)
          have hread_ru :
              S.read ((Quiver.reverse (S.graph.dart a₁)).toPath.comp u) = S.read ra₁ := by
            rw [S.read_comp, hu_read, S.read_comp, ← mul_assoc, ← S.read_comp, ← hp_mid_eq,
              hpmid_read, S.read_comp, S.read_reverse, mul_assoc, inv_mul_cancel, mul_one]
          have hra₁_red : SerreGraph.Path.IsReduced S.graph ra₁ := hpa₁.of_comp_right S.graph
          have hnot_red_revu : ¬ SerreGraph.Path.IsReduced S.graph
              ((Quiver.reverse (S.graph.dart a₁)).toPath.comp u) := by
            intro hred_revu
            have hra₁_eq := hfold.path_eq_of_read_eq S _ _ hra₁_red hred_revu hread_ru.symm
            rw [SerreGraph.Path.isReduced_comp_iff] at hpa₁
            exact hpa₁.2.2 a₁ (by simp) (S.graph.rev a₁)
              (by rw [hra₁_eq, SerreGraph.Path.darts_comp, SerreGraph.Path.darts_toPath]; simp) rfl
          have hu_pos : 1 ≤ u.length := by
            suffices h : ∀ {w : S.graph.V} (p : S.graph.Path (S.graph.src a₁) w),
                ¬ SerreGraph.Path.IsReduced S.graph
                  ((Quiver.reverse (S.graph.dart a₁)).toPath.comp p) → 1 ≤ p.length from
              h u hnot_red_revu
            intro w p hp; cases p with | nil => simp at hp | cons _ _ => simp
          obtain ⟨y, g, u', hu_eq⟩ := path_exists_head_of_length_pos u hu_pos
          have hg_eq : g.1 = a₁ := by
            by_contra hg_ne; apply hnot_red_revu
            rw [hu_eq, SerreGraph.Path.isReduced_comp_iff]
            refine ⟨SerreGraph.Path.isReduced_toPath S.graph _, hu_eq ▸ hu_red, ?_⟩
            intro d₁ hd₁ d₂ hd₂ hd_rev
            rw [SerreGraph.Path.darts_toPath, SerreGraph.reverse_val, SerreGraph.dart_val] at hd₁
            have hd₁' : d₁ = S.graph.rev a₁ := (by simpa using hd₁ : S.graph.rev a₁ = d₁).symm
            rw [SerreGraph.Path.darts_comp, List.head?_append_of_ne_nil _ (by simp),
              SerreGraph.Path.darts_toPath] at hd₂
            have hd₂' : d₂ = g.1 := (by simpa using hd₂ : g.1 = d₂).symm
            rw [hd₁', hd₂', S.graph.rev_rev] at hd_rev; exact hg_ne hd_rev
          have hya₁ : y = S.graph.tgt a₁ := g.2.2.symm.trans (congrArg S.graph.tgt hg_eq)
          subst hya₁
          have hg_hom : g = S.graph.dart a₁ := Subtype.ext (by simp [hg_eq])
          subst hg_hom
          have hu'_red : SerreGraph.Path.IsReduced S.graph u' :=
            (hu_eq ▸ hu_red).of_comp_right S.graph
          have hu'_read : S.read u' = S.read ra₁ := by
            have h1 : S.read ((Quiver.reverse (S.graph.dart a₁)).toPath.comp u) = S.read u' := by
              rw [hu_eq, ← Quiver.Path.comp_assoc, S.read_comp, S.read_comp,
                ← Quiver.Path.reverse_toPath, S.read_reverse, inv_mul_cancel, one_mul]
            exact h1.symm.trans hread_ru
          have hu'_eq : u' = ra₁ := hfold.path_eq_of_read_eq S u' ra₁ hu'_red hra₁_red hu'_read
          subst hu'_eq
          have hpmid'_red : SerreGraph.Path.IsReduced S.graph p_mid' :=
            (hp_mid_eq ▸ hpmid_red).of_comp_right S.graph
          have hfull_ra₂_red : SerreGraph.Path.IsReduced S.graph
              ((p_mid'.reverse.comp (S.graph.dart a₁).toPath).comp u') := by
            rw [Quiver.Path.comp_assoc, SerreGraph.Path.isReduced_comp_iff]
            refine ⟨(SerreGraph.Path.isReduced_reverse S.graph p_mid').mpr hpmid'_red,
              hu_eq ▸ hu_red, ?_⟩
            intro d₁ hd₁ d₂ hd₂ hd_rev
            rw [SerreGraph.Path.darts_comp, List.head?_append_of_ne_nil _ (by simp),
              SerreGraph.Path.darts_toPath, SerreGraph.dart_val] at hd₂
            have hd₂' : d₂ = a₁ := (by simpa using hd₂ : a₁ = d₂).symm
            have hlast_pmid' : S.graph.rev d₁ ∈ (SerreGraph.Path.darts S.graph p_mid').head? := by
              rw [SerreGraph.Path.darts_reverse, List.getLast?_map, List.getLast?_reverse] at hd₁
              simp only [Option.mem_def, Option.map_eq_some_iff] at hd₁
              rcases hd₁ with ⟨d₁', hd₁', rfl⟩
              rwa [S.graph.rev_rev]
            have hred_front := hp_mid_eq ▸ hpmid_red
            rw [SerreGraph.Path.isReduced_comp_iff] at hred_front
            apply hred_front.2.2 (S.graph.rev a₁) (by simp) (S.graph.rev d₁) hlast_pmid'
            rw [hd₂'] at hd_rev; rw [hd_rev, S.graph.rev_rev]
          have hra₂_read : S.read ((p_mid'.reverse.comp (S.graph.dart a₁).toPath).comp u') =
              S.read ra₂ := by
            rw [Quiver.Path.comp_assoc, ← hu_eq, S.read_comp, S.read_reverse, hu_read,
              S.read_comp, inv_mul_cancel_left]
          have hra₂_eq : (p_mid'.reverse.comp (S.graph.dart a₁).toPath).comp u' = ra₂ :=
            hfold.path_eq_of_read_eq S _ ra₂ hfull_ra₂_red (hpa₂.of_comp_right S.graph) hra₂_read
          rw [← hra₂_eq] at hpa₂
          have hsub : (qa₂.cons (S.graph.dart a₂)).comp
              ((p_mid'.reverse.comp (S.graph.dart a₁).toPath).comp u') =
              qa₂.comp (((S.graph.dart a₂).toPath.comp p_mid'.reverse).comp
                ((S.graph.dart a₁).toPath.comp u')) := by
            simp only [← Quiver.Path.comp_toPath_eq_cons, Quiver.Path.comp_assoc]
          rw [hsub] at hpa₂
          have hmid2 : SerreGraph.Path.IsReduced S.graph
              (((S.graph.dart a₂).toPath.comp p_mid'.reverse).comp
                ((S.graph.dart a₁).toPath.comp u')) := hpa₂.of_comp_right S.graph
          exact hta₂ (inCoreCycle_of_mem_reduced_path S hsa₂ hsa₁
            (S.graph.dart a₂).toPath p_mid'.reverse (hmid2.of_comp_left S.graph))
        have hm_not_head : S.graph.rev e₁ ∉ (SerreGraph.Path.darts S.graph m).head? :=
          hno_start hs₁ ht₁ hs₂ ht₂ hp₁_red hp₂_red m hm_red hm_read
        have hm_not_last : e₂ ∉ (SerreGraph.Path.darts S.graph m).getLast? := by
          intro hlast
          have hrev_head :
              S.graph.rev e₂ ∈ (SerreGraph.Path.darts S.graph m.reverse).head? := by
            obtain ⟨ys, hys⟩ := List.getLast?_eq_some_iff.mp (Option.mem_def.mp hlast)
            rw [SerreGraph.Path.darts_reverse, hys, List.reverse_append,
              List.reverse_singleton, List.singleton_append]; simp
          exact hno_start hs₂ ht₂ hs₁ ht₁ hp₂_red hp₁_red m.reverse
            ((SerreGraph.Path.isReduced_reverse S.graph m).mpr hm_red)
            (by rw [S.read_reverse, hm_read, S.read_comp, S.read_reverse, mul_inv_rev, inv_inv,
              ← S.read_reverse, ← S.read_comp])
            hrev_head
        have hfull : SerreGraph.Path.IsReduced S.graph
            ((S.graph.dart e₁).toPath.comp (m.comp (Quiver.reverse (S.graph.dart e₂)).toPath)) := by
          rw [SerreGraph.Path.isReduced_comp_iff]
          refine ⟨SerreGraph.Path.isReduced_toPath S.graph _, ?_, ?_⟩
          · rw [SerreGraph.Path.isReduced_comp_iff]
            refine ⟨hm_red, SerreGraph.Path.isReduced_toPath S.graph _, ?_⟩
            intro g₁ hg₁ g₂ hg₂ hg_eq
            rw [SerreGraph.Path.darts_toPath, SerreGraph.reverse_val, SerreGraph.dart_val] at hg₂
            have hg₂' : g₂ = S.graph.rev e₂ := (by simpa using hg₂ : S.graph.rev e₂ = g₂).symm
            have hg₁e₂ : g₁ = e₂ := S.graph.rev_injective (hg_eq.symm.trans hg₂')
            exact hm_not_last (hg₁e₂ ▸ hg₁)
          · intro g₁ hg₁ g₂ hg₂ hg_eq
            rw [SerreGraph.Path.darts_toPath, SerreGraph.dart_val] at hg₁
            have hg₁' : g₁ = e₁ := (by simpa using hg₁ : e₁ = g₁).symm
            have hne_nil : SerreGraph.Path.darts S.graph m ≠ [] :=
              darts_ne_nil_of_length_ne_zero m hmlen
            rw [SerreGraph.Path.darts_comp, List.head?_append_of_ne_nil _ hne_nil] at hg₂
            rw [hg₁'] at hg_eq
            exact hm_not_head (hg_eq ▸ hg₂)
        exact False.elim (ht₁ (inCoreCycle_of_mem_reduced_path S hs₁ hs₂ (S.graph.dart e₁).toPath
          (m.comp (Quiver.reverse (S.graph.dart e₂)).toPath) hfull))
    let Γ₀ := coreCycleGraph S v₀ hv₀
    have hfinE : Fintype S.graph.E := Fintype.ofFinite S.graph.E
    have hfinV₀ : Fintype Γ₀.graph.V := Fintype.ofFinite {v : S.graph.V // InCoreCycle S v}
    have hfinE₀ : Fintype Γ₀.graph.E := Fintype.ofFinite
      {e : S.graph.E // InCoreCycle S (S.graph.src e) ∧ InCoreCycle S (S.graph.tgt e)}
    have heven : Even (Fintype.card Γ₀.graph.E) :=
      even_card_of_fixedPointFree_invol (Fintype.card Γ₀.graph.E) Γ₀.graph.rev rfl
        Γ₀.graph.rev_rev Γ₀.graph.rev_ne
    let outS (v : Γ₀.graph.V) := {e : S.graph.E // S.graph.src e = v.1}
    have hcard_outS : ∀ v : Γ₀.graph.V, Fintype.card (outS v) = 2 * Fintype.card α := by
      intro v
      let eqv : outS v ≃ α × Bool := {
        toFun := fun e => S.label e.1
        invFun := fun l => ⟨(hall v.1 v.2 l).choose, (hall v.1 v.2 l).choose_spec.1⟩
        left_inv := fun e => Subtype.ext ((S.isFolded_def.mp hfold) _ e.1
          ((hall v.1 v.2 _).choose_spec.1.trans e.2.symm) (hall v.1 v.2 _).choose_spec.2)
        right_inv := fun l => (hall v.1 v.2 l).choose_spec.2 }
      rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_bool, mul_comm]
    let totalOut := Σ v : Γ₀.graph.V, outS v
    have hcard_totalOut :
        Fintype.card totalOut = Fintype.card Γ₀.graph.V * (2 * Fintype.card α) := by
      dsimp only [totalOut]; rw [Fintype.card_sigma]; simp [hcard_outS]
    let emb : Γ₀.graph.E ↪ totalOut := {
      toFun := fun e => ⟨⟨S.graph.src e.1, e.2.1⟩, ⟨e.1, rfl⟩⟩
      inj' := fun _ _ h => Subtype.ext (congrArg (fun x : totalOut => x.2.1) h) }
    let stemOut : totalOut := ⟨⟨S.graph.src e_stem, hsrc_stem⟩, ⟨e_stem, rfl⟩⟩
    have hcompl : ∀ x : totalOut, x ∉ Set.range emb ↔ x = stemOut := by
      intro ⟨⟨v, hv⟩, ⟨e, hs⟩⟩
      simp only [Set.mem_range, emb, stemOut]
      refine ⟨fun hnot => ?_, ?_⟩
      · have hntgt : ¬ InCoreCycle S (S.graph.tgt e) := fun ht =>
          hnot ⟨⟨e, hs.symm ▸ hv, ht⟩, by dsimp only at hs; subst hs; rfl⟩
        have heq := huniq_stem e (hs.symm ▸ hv) hntgt
        subst heq; dsimp only at hs; subst hs; rfl
      · rintro hst ⟨⟨e', _, he'2⟩, hmk⟩
        have he'e : e' = e_stem :=
          (congrArg (fun z : totalOut => z.2.1) hmk).trans
            (congrArg (fun z : totalOut => z.2.1) hst)
        subst he'e; exact htgt_stem he'2
    have hcard_split : Fintype.card Γ₀.graph.E + 1 = Fintype.card totalOut := by
      have h1 := Fintype.card_subtype_compl (fun x : totalOut => x ∈ Set.range emb)
      have h2 : Fintype.card {x : totalOut // x ∈ Set.range emb} = Fintype.card Γ₀.graph.E :=
        (Fintype.card_of_bijective (f := fun e : Γ₀.graph.E =>
          (⟨emb e, Set.mem_range_self e⟩ : {x : totalOut // x ∈ Set.range emb}))
          ⟨fun _ _ h => emb.injective (congrArg Subtype.val h),
           by rintro ⟨x, e, rfl⟩; exact ⟨e, rfl⟩⟩).symm
      have h3 : Fintype.card {x : totalOut // x ∉ Set.range emb} = 1 :=
        Fintype.card_eq_one_iff.mpr
          ⟨⟨stemOut, (hcompl stemOut).mpr rfl⟩, fun ⟨x, hx⟩ => Subtype.ext ((hcompl x).mp hx)⟩
      have := Fintype.card_subtype_le (fun x : totalOut => x ∈ Set.range emb); omega
    have hmul : 2 ∣ Fintype.card totalOut :=
      ⟨Fintype.card Γ₀.graph.V * Fintype.card α, by rw [hcard_totalOut, Nat.mul_left_comm]⟩
    rcases hmul with ⟨m, hm⟩; rcases heven with ⟨k, hk⟩; omega
private lemma isReduced_append_singleton {α : Type*} {w : List (α × Bool)}
    (hw : FreeGroup.IsReduced w) {x : α × Bool}
    (hx : ∀ y ∈ w.getLast?, y.1 = x.1 → y.2 = x.2) :
    FreeGroup.IsReduced (w ++ [x]) := by
  rw [FreeGroup.IsReduced, List.isChain_append]
  refine ⟨hw, List.isChain_singleton x, ?_⟩
  intro y hy z hz hfst
  simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hz
  subst hz; exact hx y hy hfst
private lemma extend_reduced_right {α : Type*} [Fintype α] (hα : 2 ≤ Fintype.card α)
    (w : List (α × Bool)) (hw : FreeGroup.IsReduced w) :
    ∀ n : ℕ, ∃ u : List (α × Bool), FreeGroup.IsReduced (w ++ u) ∧ u.length = n
  | 0 => ⟨[], by simpa using hw, rfl⟩
  | n + 1 => by
    obtain ⟨u, hwu, hlen⟩ := extend_reduced_right hα w hw n
    cases hlast : (w ++ u).getLast? with
    | none =>
      obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
      rw [List.getLast?_eq_none_iff] at hlast
      refine ⟨u ++ [(a, true)], ?_, by simp [hlen]⟩
      rw [← List.append_assoc, hlast]; exact FreeGroup.IsReduced.singleton (a := (a, true))
    | some last =>
      have hne : ∃ a : α, a ≠ last.1 := by
        by_contra hall; push Not at hall
        have hle : Fintype.card α ≤ 1 :=
          Fintype.card_le_one_iff.mpr fun x y => (hall x).trans (hall y).symm
        omega
      obtain ⟨a, ha⟩ := hne
      refine ⟨u ++ [(a, true)], ?_, by simp [hlen]⟩
      rw [← List.append_assoc]
      refine isReduced_append_singleton hwu ?_
      intro y hy h1
      rw [hlast, Option.mem_def, Option.some.injEq] at hy
      subst hy; exact absurd h1 ha.symm
private lemma isReduced_invRev_iff {α : Type*} (L : List (α × Bool)) :
    FreeGroup.IsReduced (FreeGroup.invRev L) ↔ FreeGroup.IsReduced L := by
  simp only [FreeGroup.IsReduced, FreeGroup.invRev, List.isChain_map, List.isChain_reverse]
  exact ⟨fun h => h.imp fun x y hab h1 => by
      have := hab h1.symm; cases hb1 : x.2 <;> cases hb2 : y.2 <;> simp_all,
    fun h => h.imp fun x y hab h1 => by
      have := hab h1.symm; cases hb1 : x.2 <;> cases hb2 : y.2 <;> simp_all⟩
private lemma extend_reduced_left {α : Type*} [Fintype α] (hα : 2 ≤ Fintype.card α)
    (w : List (α × Bool)) (hw : FreeGroup.IsReduced w) (n : ℕ) :
    ∃ u : List (α × Bool), FreeGroup.IsReduced (u ++ w) ∧ u.length = n := by
  obtain ⟨u', hu', hlen⟩ :=
    extend_reduced_right hα (FreeGroup.invRev w) ((isReduced_invRev_iff w).mpr hw) n
  refine ⟨FreeGroup.invRev u', ?_, by simp [hlen]⟩
  rw [← isReduced_invRev_iff, FreeGroup.invRev_append, FreeGroup.invRev_invRev]; exact hu'
private lemma exists_inCoreCycle_on_long_reduced_path {α : Type*} (S : StallingsGraph α)
    [Finite S.graph.V] {a b : S.graph.V} (p : S.graph.Path a b)
    (hp : SerreGraph.Path.IsReduced S.graph p) (hlen : Nat.card S.graph.V ≤ p.length) :
    ∃ (x : S.graph.V) (p₁ : S.graph.Path a x) (p₂ : S.graph.Path x b),
      p = p₁.comp p₂ ∧ InCoreCycle S x := by
  obtain ⟨x, p₁, p₂, q₂, hsplit, h2⟩ := exists_loop_decomp_of_card_le p hlen
  have hp₂_red : SerreGraph.Path.IsReduced S.graph p₂ :=
    ((hsplit ▸ hp).of_comp_left S.graph).of_comp_right S.graph
  obtain ⟨z, u₁, u₂, c, hu_split, hc_red, hc_pos⟩ :=
    exists_cyclicallyReduced_decomp S.graph p₂.length p₂ rfl hp₂_red h2
  refine ⟨z, p₁.comp u₁, u₂.comp q₂, ?_, ⟨c, hc_red, hc_pos⟩⟩
  rw [hsplit, hu_split, Quiver.Path.comp_assoc, Quiver.Path.comp_assoc, Quiver.Path.comp_assoc]
private lemma isReduced_path_of_isReduced_word {α : Type*} (Γ : StallingsGraph α)
    {u v : Γ.graph.V} (p : Γ.graph.Path u v) (hw : FreeGroup.IsReduced (Γ.word p)) :
    SerreGraph.Path.IsReduced Γ.graph p := by
  induction p with
  | nil => simp
  | @cons y _ p' e ihp =>
    cases p' with
    | nil => exact SerreGraph.Path.isReduced_toPath Γ.graph e
    | @cons z _ p'' f =>
      rw [Γ.word_cons, Γ.word_cons, List.append_assoc, List.singleton_append] at hw
      have hp_ch : List.IsChain (fun a b => a.1 = b.1 → a.2 = b.2)
          (Γ.word p'' ++ Γ.label f.1 :: [Γ.label e.1]) := hw
      simp only [List.isChain_append_cons_cons, List.isChain_singleton, and_true] at hp_ch
      rw [SerreGraph.Path.isReduced_cons_cons]
      refine ⟨ihp (by rw [Γ.word_cons]; exact hp_ch.1), fun hef => ?_⟩
      have hlab := congrArg Γ.label hef; rw [Γ.label_rev] at hlab
      have hsame := hp_ch.2 (congrArg Prod.fst hlab).symm
      have hsnd := congrArg Prod.snd hlab; rw [hsame] at hsnd
      exact Bool.not_ne_self _ hsnd.symm

/-- **Theorem A.2 (`\label{T:killer}`)**: Every finitely generated subgroup `G` of infinite index
in a free group `FreeGroup α` on a finite alphabet of size at least `2` admits a killer word. -/
theorem exists_isKillerWord_of_fg_of_infiniteIndex {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 2 ≤ Fintype.card α) {G : Subgroup (FreeGroup α)}
    (hG : G.FG) (hinf : G.index = 0) :
    ∃ w : FreeGroup α, IsKillerWord G w := by
  classical
  by_cases hGbot : G = ⊥
  · obtain ⟨a⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card α)
    refine ⟨FreeGroup.of a, FreeGroup.of_ne_one a, fun g hg => ?_⟩
    rw [hGbot, Subgroup.mem_bot] at hg; subst hg; simp
  · obtain ⟨ws, hsub⟩ := StallingsGraph.exists_subgroup_stallingsGraph_eq hG
    let S := StallingsGraph.stallingsGraph ws
    have hfinV : Finite S.graph.V := StallingsGraph.stallingsGraph_finite_vertex ws
    have hfinE : Finite S.graph.E := StallingsGraph.stallingsGraph_finite_dart ws
    have hfold : S.IsFolded := StallingsGraph.stallingsGraph_isFolded ws
    have hcore : S.graph.IsCore S.base := StallingsGraph.stallingsGraph_isCore ws
    have hconn : S.graph.Connected := StallingsGraph.stallingsGraph_connected ws
    obtain ⟨v₀, hv₀⟩ := exists_inCoreCycle hGbot hsub
    obtain ⟨v_bad, hv_bad_in, hv_bad_not⟩ :=
      exists_inCoreCycle_not_hasFullOut hinf hfold hcore hconn hsub v₀ hv₀
    have hfinCore : Finite (coreCycleGraph S v₀ hv₀).graph.V :=
      @Subtype.finite S.graph.V hfinV (InCoreCycle S)
    obtain ⟨Γ₀, hfinV₀, v_bad₀, hfold₀, hconn₀, hval₀, ⟨l, hl_no₀⟩, hex_core_path⟩ :
        ∃ (Γ₀ : StallingsGraph α) (_ : Fintype Γ₀.graph.V) (v_bad₀ : Γ₀.graph.V),
          Γ₀.IsFolded ∧ Γ₀.graph.Connected ∧
          (∀ v : Γ₀.graph.V, ∃ e₁ e₂ : Γ₀.graph.E,
            Γ₀.graph.src e₁ = v ∧ Γ₀.graph.src e₂ = v ∧ e₁ ≠ e₂) ∧
          (∃ l : α × Bool, ∀ e : Γ₀.graph.E, Γ₀.graph.src e = v_bad₀ → Γ₀.label e ≠ l) ∧
          (∀ (x₁ x₂ : S.graph.V) (hx₁ : InCoreCycle S x₁) (hx₂ : InCoreCycle S x₂)
              (q : S.graph.Path x₁ x₂), SerreGraph.Path.IsReduced S.graph q →
            ∃ (u₁ u₂ : Γ₀.graph.V) (q₀ : Γ₀.graph.Path u₁ u₂), S.word q = Γ₀.word q₀) := by
      refine ⟨coreCycleGraph S v₀ hv₀, @Fintype.ofFinite _ hfinCore, ⟨v_bad, hv_bad_in⟩,
        coreCycleGraph_isFolded hfold v₀ hv₀, coreCycleGraph_connected hconn v₀ hv₀, ?_, ?_, ?_⟩
      · intro v
        obtain ⟨e₁, e₂, hs₁, ht₁, hs₂, ht₂, hne⟩ := inCoreCycle_two_outgoing S v.2
        exact ⟨⟨e₁, hs₁.symm ▸ v.2, ht₁⟩, ⟨e₂, hs₂.symm ▸ v.2, ht₂⟩,
          Subtype.ext hs₁, Subtype.ext hs₂, fun h => hne (congrArg Subtype.val h)⟩
      · have hv_bad_not' := hv_bad_not
        rw [HasFullOut] at hv_bad_not'; push Not at hv_bad_not'
        obtain ⟨l, hl_no⟩ := hv_bad_not'
        exact ⟨l, fun e hs => hl_no e.1 (congrArg Subtype.val hs)⟩
      · intro x₁ x₂ hx₁ hx₂ q hq
        obtain ⟨q₀, hq₀⟩ := exists_coreCyclePath_word_eq (hv₀ := hv₀) q hx₁ hx₂ hq
        exact ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, q₀, hq₀⟩
    let vs : List Γ₀.graph.V := (Finset.univ : Finset Γ₀.graph.V).toList
    let Avoids (w : List (α × Bool)) (v : Γ₀.graph.V) : Prop :=
      ∀ (u : Γ₀.graph.V) (p : Γ₀.graph.Path v u), Γ₀.word p ≠ w
    have hind : ∀ (k : ℕ) (hk : k ≤ vs.length),
        ∃ w : List (α × Bool), FreeGroup.IsReduced w ∧ 1 ≤ w.length ∧
          ∀ (i : ℕ) (hi : i < k), Avoids w (vs[i]) := by
      intro k
      induction k with
      | zero =>
        intro _
        obtain ⟨w₀, hw₀, hlen₀⟩ := extend_reduced_right hα [] (by simp [FreeGroup.IsReduced]) 1
        exact ⟨w₀, by simpa using hw₀, by omega, fun i hi => by omega⟩
      | succ k ih =>
        intro hk
        obtain ⟨w, hw_red, hw_pos, hw_av⟩ := ih (by omega)
        let v := vs[k]
        by_cases hv_av : Avoids w v
        · refine ⟨w, hw_red, hw_pos, fun i hi => ?_⟩
          by_cases hik : i = k
          · subst hik; exact hv_av
          · exact hw_av i (by omega)
        · simp only [Avoids, not_forall, not_ne_iff] at hv_av
          obtain ⟨u, p, hp_word⟩ := hv_av
          have hp_red := isReduced_path_of_isReduced_word Γ₀ p (hp_word ▸ hw_red)
          obtain ⟨π, hπ_red⟩ := exists_isReduced_path_prefix Γ₀.graph hconn₀ hval₀ p hp_red v_bad₀
          let w' := Γ₀.word (p.comp π) ++ [l]
          have hp_pos : 1 ≤ p.length := by rw [← word_length_eq Γ₀ p, hp_word]; exact hw_pos
          have hpπ_pos : 1 ≤ (p.comp π).length := by rw [Quiver.Path.length_comp]; omega
          obtain ⟨x_last, q_last, f_last, hq_last⟩ :=
            path_exists_last_of_length_pos (p.comp π) hpπ_pos
          have hl_ne_inv : l ≠ ((Γ₀.label f_last.1).1, !(Γ₀.label f_last.1).2) := by
            intro heq_inv; apply hl_no₀ (Γ₀.graph.rev f_last.1)
            · rw [Γ₀.graph.src_rev]; exact f_last.2.2
            · rw [Γ₀.label_rev]; exact heq_inv.symm
          have hw'_red : FreeGroup.IsReduced w' := by
            refine isReduced_append_singleton (hfold₀.isReduced_word Γ₀ (p.comp π) hπ_red) ?_
            intro y hy hfst
            rw [hq_last, Γ₀.word_cons, List.getLast?_append_of_ne_nil _ (by simp),
              List.getLast?_singleton, Option.mem_def, Option.some.injEq] at hy
            subst hy
            by_contra hne_b
            exact hl_ne_inv (Prod.ext hfst.symm
              (by cases h1 : l.2 <;> cases h2 : (Γ₀.label f_last.1).2 <;> simp_all))
          have hw_pref : w <+: w' := ⟨Γ₀.word π ++ [l], by
            dsimp only [w']; rw [Γ₀.word_comp, hp_word, List.append_assoc]⟩
          have hw'_len : w'.length = (p.comp π).length + 1 := by
            simp [w', word_length_eq]; omega
          refine ⟨w', hw'_red, by omega, fun i hi => ?_⟩
          by_cases hik : i = k
          · subst hik; intro z p' hp'
            have hp'_len : p'.length = (p.comp π).length + 1 := by
              have := word_length_eq Γ₀ p'; have := congrArg List.length hp'; omega
            cases p' with
            | nil => simp at hp'_len
            | cons p'_pre d =>
              rw [Γ₀.word_cons] at hp'
              obtain ⟨hword_pre, hlab_d⟩ := List.append_inj' hp' (by simp)
              simp only [List.singleton_inj] at hlab_d
              have hu'_eq := hfold₀.eq_tgt_of_word_eq Γ₀ p'_pre (p.comp π) hword_pre
              exact hl_no₀ d.1 (d.2.1.trans hu'_eq) hlab_d
          · intro z p' hp'
            obtain ⟨t, ht⟩ := hw_pref
            have hlen_le : w.length ≤ p'.length := by
              have := congrArg List.length hp'
              rw [← ht, List.length_append, word_length_eq] at this; omega
            obtain ⟨u', p'_pre, p'_suf, rfl, hpre_len⟩ := path_split_at p' w.length hlen_le
            rw [Γ₀.word_comp, ← ht] at hp'
            exact hw_av i (by omega) u' p'_pre
              (List.append_inj hp' ((word_length_eq Γ₀ p'_pre).trans hpre_len)).1
    obtain ⟨w_m, hw_m_red, hw_m_pos, hw_m_av⟩ := hind vs.length le_rfl
    have hall_av : ∀ v : Γ₀.graph.V, Avoids w_m v := fun v => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (Finset.mem_toList.mpr (Finset.mem_univ v))
      exact hw_m_av i hi
    let N := Nat.card S.graph.V
    obtain ⟨u_pre, hpre_red, hpre_len⟩ := extend_reduced_left hα w_m hw_m_red N
    obtain ⟨u_post, hfinal_red, hpost_len⟩ := extend_reduced_right hα (u_pre ++ w_m) hpre_red N
    let w_final := u_pre ++ w_m ++ u_post
    have hto : (FreeGroup.mk w_final).toWord = w_final :=
      FreeGroup.toWord_mk.trans hfinal_red.reduce_eq
    refine ⟨FreeGroup.mk w_final, fun h1 => ?_, fun g hg hinfx => ?_⟩
    · rw [h1, FreeGroup.toWord_one] at hto
      have := congrArg List.length hto; simp [w_final] at this; omega
    · rw [← hsub, S.mem_subgroup_iff_exists_reduced_path] at hg
      obtain ⟨γ, hγ_red, hγ_read⟩ := hg
      have hg_word : g.toWord = S.word γ := hγ_read ▸ hfold.toWord_read_eq_word S γ hγ_red
      rw [hto, hg_word] at hinfx; obtain ⟨pref, suff, hγ_word⟩ := hinfx
      have htot_len : γ.length = (pref.length + N) + (w_m.length + (N + suff.length)) := by
        rw [← word_length_eq S γ, ← hγ_word]; simp [w_final, hpre_len, hpost_len]; omega
      obtain ⟨x₁, γ₁, γ_rest, hγ₁, hlen₁⟩ := path_split_at γ (pref.length + N) (by omega)
      obtain ⟨x₂, γ_wm, γ₂, hγ₂, hlen_wm⟩ := path_split_at γ_rest w_m.length (by
        have := congrArg Quiver.Path.length hγ₁; simp [hlen₁] at this; omega)
      have hlen₂ : γ₂.length = N + suff.length := by
        have := congrArg Quiver.Path.length hγ₂; simp [hlen_wm] at this
        have := congrArg Quiver.Path.length hγ₁; simp [hlen₁] at this; omega
      have hγ₁_red : SerreGraph.Path.IsReduced S.graph γ₁ := (hγ₁ ▸ hγ_red).of_comp_left S.graph
      have hγ₂_red : SerreGraph.Path.IsReduced S.graph γ₂ := by
        rw [hγ₁, hγ₂] at hγ_red; exact (hγ_red.of_comp_right S.graph).of_comp_right S.graph
      obtain ⟨z₁, γ₁a, γ₁b, hγ₁_split, hz₁⟩ :=
        exists_inCoreCycle_on_long_reduced_path S γ₁ hγ₁_red (by omega)
      obtain ⟨z₂, γ₂a, γ₂b, hγ₂_split, hz₂⟩ :=
        exists_inCoreCycle_on_long_reduced_path S γ₂ hγ₂_red (by omega)
      have hγ_full : γ = (γ₁a.comp (γ₁b.comp (γ_wm.comp γ₂a))).comp γ₂b := by
        rw [hγ₁, hγ₂, hγ₁_split, hγ₂_split]; simp only [Quiver.Path.comp_assoc]
      have hmid_red : SerreGraph.Path.IsReduced S.graph (γ₁b.comp (γ_wm.comp γ₂a)) :=
        ((hγ_full ▸ hγ_red).of_comp_left S.graph).of_comp_right S.graph
      have hx₁ : InCoreCycle S x₁ :=
        inCoreCycle_of_mem_reduced_path S hz₁ hz₂ γ₁b (γ_wm.comp γ₂a) hmid_red
      have hx₂ : InCoreCycle S x₂ := by
        rw [← Quiver.Path.comp_assoc] at hmid_red
        exact inCoreCycle_of_mem_reduced_path S hz₁ hz₂ (γ₁b.comp γ_wm) γ₂a hmid_red
      obtain ⟨u₁, u₂, γ_wm₀, hγ_wm₀_word⟩ := hex_core_path x₁ x₂ hx₁ hx₂ γ_wm
        ((hmid_red.of_comp_right S.graph).of_comp_left S.graph)
      have hword_wm : S.word γ_wm = w_m := by
        rw [hγ₁, hγ₂, S.word_comp, S.word_comp] at hγ_word
        have heq_list : (pref ++ u_pre) ++ (w_m ++ (u_post ++ suff)) =
            S.word γ₁ ++ (S.word γ_wm ++ S.word γ₂) := by
          simpa [w_final, List.append_assoc] using hγ_word
        have hrest := (List.append_inj heq_list
          (by simp [hlen₁, hpre_len] : (pref ++ u_pre).length = (S.word γ₁).length)).2
        exact ((List.append_inj hrest
          (by simp [hlen_wm] : w_m.length = (S.word γ_wm).length)).1).symm
      exact hall_av u₁ u₂ γ_wm₀ (hγ_wm₀_word.symm.trans hword_wm)

/-- **Lemma 3.5 (`\label{lem:Pagliantini Rolli}`)**: For any `n ≥ 2`, every finitely generated
subgroup `G ≤ FreeGroup (Fin n)` of infinite index admits a killer word. -/
theorem exists_isKillerWord_pagliantini_rolli {n : ℕ} (hn : 2 ≤ n)
    {G : Subgroup (FreeGroup (Fin n))} (hG : G.FG) (hinf : G.index = 0) :
    ∃ w : FreeGroup (Fin n), IsKillerWord G w :=
  exists_isKillerWord_of_fg_of_infiniteIndex (by simpa using hn) hG hinf

end KillerWord

/-! ### Appendix A, Example A.3: Explicit Killer Word in Rank 2 -/

section ExampleA3

/-- Initial vertex of each dart `0, ..., 17` in Example A.3. -/
def exDartSrc (e : Fin 18) : Fin 7 :=
  match e.1 with
  | 0 | 5 | 6 | 13 => 0
  | 3 | 4 => 1
  | 1 | 2 | 14 => 2
  | 15 | 17 => 3
  | 7 | 8 | 16 => 4
  | 9 | 10 => 5
  | _ => 6

/-- Reversal involution on the darts `0, ..., 17` in Example A.3. -/
def exDartRev (e : Fin 18) : Fin 18 :=
  match e.1 with
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4
  | 6 => 7 | 7 => 6 | 8 => 9 | 9 => 8 | 10 => 11 | 11 => 10
  | 12 => 13 | 13 => 12 | 14 => 15 | 15 => 14 | 16 => 17 | _ => 16

/-- Signed-letter label of each dart `0, ..., 17` in Example A.3 (`0` = `a`, `1` = `b`). -/
def exDartLabel (e : Fin 18) : Fin 2 × Bool :=
  match e.1 with
  | 0 | 2 | 4 | 16 => (0, true)
  | 1 | 3 | 5 | 17 => (0, false)
  | 6 | 8 | 10 | 12 | 14 => (1, true)
  | _ => (1, false)

/-- The 7-vertex folded Stallings core graph of `⟨a b a⁻¹ b⁻¹, b⁴, a³⟩ ≤ FreeGroup (Fin 2)` from
Example A.3 (`\label{E:killer}`). Vertices `0, ..., 6` correspond to `v₀, ..., v₆` in the
figure, with `v₀ = 0` as basepoint. -/
def exStallingsGraph : StallingsGraph (Fin 2) where
  graph := {
    V := Fin 7, E := Fin 18, src := exDartSrc, rev := exDartRev
    rev_rev := by decide, rev_ne := by decide }
  base := 0
  label := exDartLabel
  label_rev := by decide

/-- The subgroup `G = ⟨a b a⁻¹ b⁻¹, b⁴, a³⟩ ≤ FreeGroup (Fin 2)` from Example A.3. -/
def exSubgroup : Subgroup (FreeGroup (Fin 2)) :=
  let a : FreeGroup (Fin 2) := FreeGroup.of 0
  let b : FreeGroup (Fin 2) := FreeGroup.of 1
  Subgroup.closure {a * b * a⁻¹ * b⁻¹, b ^ 4, a ^ 3}

/-- `exStallingsGraph` is folded: distinct outgoing darts at each vertex carry distinct labels. -/
theorem exStallingsGraph_isFolded : exStallingsGraph.IsFolded := by
  rw [exStallingsGraph.isFolded_def]
  exact (by decide : ∀ e f : Fin 18,
    exDartSrc e = exDartSrc f → exDartLabel e = exDartLabel f → e = f)
private def exV (v : exStallingsGraph.graph.V) : Fin 7 := v
private def exE (e : exStallingsGraph.graph.E) : Fin 18 := e
private abbrev exAr (k : Fin 18) : exStallingsGraph.graph.E := k

@[simp] private lemma exStallingsGraph_label (e : exStallingsGraph.graph.E) :
    exStallingsGraph.label e = exDartLabel (exE e) := rfl
private lemma exStallingsGraph_src_ar (k : Fin 18) :
    exStallingsGraph.graph.src (exAr k) = exDartSrc k := rfl
private lemma exStallingsGraph_tgt_ar (k : Fin 18) :
    exStallingsGraph.graph.tgt (exAr k) = exDartSrc (exDartRev k) := rfl
private lemma exStallingsGraph_label_ar (k : Fin 18) :
    exStallingsGraph.label (exAr k) = exDartLabel k := rfl
private abbrev exV0 : exStallingsGraph.graph.V := exStallingsGraph.base
private abbrev exV1 : exStallingsGraph.graph.V := (1 : Fin 7)
private abbrev exV2 : exStallingsGraph.graph.V := (2 : Fin 7)
private abbrev exV3 : exStallingsGraph.graph.V := (3 : Fin 7)
private abbrev exV4 : exStallingsGraph.graph.V := (4 : Fin 7)
private abbrev exV5 : exStallingsGraph.graph.V := (5 : Fin 7)
private abbrev exV6 : exStallingsGraph.graph.V := (6 : Fin 7)
private def exD0 : exV0 ⟶ exV2 := ⟨(0 : Fin 18), rfl, rfl⟩
private def exD2 : exV2 ⟶ exV1 := ⟨(2 : Fin 18), rfl, rfl⟩
private def exD4 : exV1 ⟶ exV0 := ⟨(4 : Fin 18), rfl, rfl⟩
private def exD6 : exV0 ⟶ exV4 := ⟨(6 : Fin 18), rfl, rfl⟩
private def exD8 : exV4 ⟶ exV5 := ⟨(8 : Fin 18), rfl, rfl⟩
private def exD10 : exV5 ⟶ exV6 := ⟨(10 : Fin 18), rfl, rfl⟩
private def exD12 : exV6 ⟶ exV0 := ⟨(12 : Fin 18), rfl, rfl⟩
private def exD14 : exV2 ⟶ exV3 := ⟨(14 : Fin 18), rfl, rfl⟩
private def exD17 : exV3 ⟶ exV4 := ⟨(17 : Fin 18), rfl, rfl⟩
private def exD7 : exV4 ⟶ exV0 := ⟨(7 : Fin 18), rfl, rfl⟩
private def exCycleA : exStallingsGraph.graph.Path exStallingsGraph.base exStallingsGraph.base :=
  ((Quiver.Path.nil.cons exD0).cons exD2).cons exD4
private def exCycleB : exStallingsGraph.graph.Path exStallingsGraph.base exStallingsGraph.base :=
  (((Quiver.Path.nil.cons exD6).cons exD8).cons exD10).cons exD12
private def exCycleComm : exStallingsGraph.graph.Path exStallingsGraph.base exStallingsGraph.base :=
  (((Quiver.Path.nil.cons exD0).cons exD14).cons exD17).cons exD7
private lemma exCycles_isReduced :
    SerreGraph.Path.IsReduced exStallingsGraph.graph exCycleA ∧
    SerreGraph.Path.IsReduced exStallingsGraph.graph exCycleA.reverse ∧
    SerreGraph.Path.IsReduced exStallingsGraph.graph exCycleB ∧
    SerreGraph.Path.IsReduced exStallingsGraph.graph exCycleB.reverse ∧
    SerreGraph.Path.IsReduced exStallingsGraph.graph exCycleComm ∧
    SerreGraph.Path.IsReduced exStallingsGraph.graph exCycleComm.reverse := by
  simp only [exCycleA, exCycleB, exCycleComm, exD0, exD2, exD4, exD6, exD8,
    exD10, exD12, exD14, exD17, exD7, SerreGraph.Path.isReduced_iff_isChain,
    SerreGraph.Path.darts_reverse, SerreGraph.Path.darts_cons, SerreGraph.Path.darts_nil,
    List.nil_append]
  simp only [exStallingsGraph, exDartRev]; decide

/-- `exStallingsGraph` is a based core at vertex `0` (`v₀`). -/
theorem exStallingsGraph_isCore :
    exStallingsGraph.graph.IsCore exStallingsGraph.base := by
  rw [SerreGraph.isCore_iff]
  obtain ⟨hrA, hrAr, hrB, hrBr, hrC, hrCr⟩ := exCycles_isReduced
  refine ⟨?_, ?_⟩
  · change ∀ v : Fin 7, Nonempty (exStallingsGraph.graph.Path exStallingsGraph.base v)
    intro v; fin_cases v
    · exact ⟨.nil⟩
    · exact ⟨(Quiver.Path.nil.cons exD0).cons exD2⟩
    · exact ⟨Quiver.Path.nil.cons exD0⟩
    · exact ⟨(Quiver.Path.nil.cons exD0).cons exD14⟩
    · exact ⟨Quiver.Path.nil.cons exD6⟩
    · exact ⟨(Quiver.Path.nil.cons exD6).cons exD8⟩
    · exact ⟨((Quiver.Path.nil.cons exD6).cons exD8).cons exD10⟩
  · have hRevMem : ∀ {u v : exStallingsGraph.graph.V} (p : exStallingsGraph.graph.Path u v)
        (k : Fin 18),
        exStallingsGraph.graph.rev (exAr k) ∈ SerreGraph.Path.darts exStallingsGraph.graph p →
        exAr k ∈ SerreGraph.Path.darts exStallingsGraph.graph p.reverse := fun p k hk ↦ by
      simpa [exStallingsGraph.graph.rev_rev] using
        List.mem_map_of_mem (f := exStallingsGraph.graph.rev) (List.mem_reverse.mpr hk)
    have hFwd : ∀ (p : exStallingsGraph.graph.Path exStallingsGraph.base exStallingsGraph.base)
        (k : Fin 18), exAr k ∈ SerreGraph.Path.darts exStallingsGraph.graph p →
        SerreGraph.Path.IsReduced exStallingsGraph.graph p →
        ∃ q : exStallingsGraph.graph.Path exStallingsGraph.base exStallingsGraph.base,
          SerreGraph.Path.IsReduced exStallingsGraph.graph q ∧
          exAr k ∈ SerreGraph.Path.darts exStallingsGraph.graph q :=
      fun p _ hk hred => ⟨p, hred, hk⟩
    change ∀ e : Fin 18, ∃ p : exStallingsGraph.graph.Path exStallingsGraph.base
      exStallingsGraph.base, SerreGraph.Path.IsReduced exStallingsGraph.graph p ∧
      exAr e ∈ SerreGraph.Path.darts exStallingsGraph.graph p
    intro e; fin_cases e
    all_goals first
      | (apply hFwd exCycleA _ _ hrA
         simp only [exCycleA, exD0, exD2, exD4, SerreGraph.Path.darts_cons,
           SerreGraph.Path.darts_nil, List.nil_append, exAr]
         dsimp only [exStallingsGraph]; change _ ∈ (_ : List (Fin 18)); decide)
      | (apply hFwd exCycleA.reverse _ _ hrAr; apply hRevMem exCycleA
         simp only [exCycleA, exD0, exD2, exD4, SerreGraph.Path.darts_cons,
           SerreGraph.Path.darts_nil, List.nil_append, exAr]
         dsimp only [exStallingsGraph, exDartRev]; change _ ∈ (_ : List (Fin 18)); decide)
      | (apply hFwd exCycleB _ _ hrB
         simp only [exCycleB, exD6, exD8, exD10, exD12, SerreGraph.Path.darts_cons,
           SerreGraph.Path.darts_nil, List.nil_append, exAr]
         dsimp only [exStallingsGraph]; change _ ∈ (_ : List (Fin 18)); decide)
      | (apply hFwd exCycleB.reverse _ _ hrBr; apply hRevMem exCycleB
         simp only [exCycleB, exD6, exD8, exD10, exD12, SerreGraph.Path.darts_cons,
           SerreGraph.Path.darts_nil, List.nil_append, exAr]
         dsimp only [exStallingsGraph, exDartRev]; change _ ∈ (_ : List (Fin 18)); decide)
      | (apply hFwd exCycleComm _ _ hrC
         simp only [exCycleComm, exD0, exD14, exD17, exD7, SerreGraph.Path.darts_cons,
           SerreGraph.Path.darts_nil, List.nil_append, exAr]
         dsimp only [exStallingsGraph]; change _ ∈ (_ : List (Fin 18)); decide)
      | (apply hFwd exCycleComm.reverse _ _ hrCr; apply hRevMem exCycleComm
         simp only [exCycleComm, exD0, exD14, exD17, exD7, SerreGraph.Path.darts_cons,
           SerreGraph.Path.darts_nil, List.nil_append, exAr]
         dsimp only [exStallingsGraph, exDartRev]; change _ ∈ (_ : List (Fin 18)); decide)
private def exPot (v : exStallingsGraph.graph.V) : FreeGroup (Fin 2) :=
  match (exV v).1 with
  | 0 => 1 | 1 => FreeGroup.of 0 ^ 2 | 2 => FreeGroup.of 0 | 3 => FreeGroup.of 0 * FreeGroup.of 1
  | 4 => FreeGroup.of 1 | 5 => FreeGroup.of 1 ^ 2 | _ => FreeGroup.of 1 ^ 3
private lemma ex_of_mk :
    FreeGroup.mk [((0 : Fin 2), true)] = FreeGroup.of 0 ∧
    FreeGroup.mk [((0 : Fin 2), false)] = (FreeGroup.of 0)⁻¹ ∧
    FreeGroup.mk [((1 : Fin 2), true)] = FreeGroup.of 1 ∧
    FreeGroup.mk [((1 : Fin 2), false)] = (FreeGroup.of 1)⁻¹ := by
  refine ⟨rfl, ?_, rfl, ?_⟩ <;> simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev]
private lemma exDart_pot_mem : ∀ e : exStallingsGraph.graph.E,
    exPot (exStallingsGraph.graph.src e) * FreeGroup.mk [exStallingsGraph.label e] *
      (exPot (exStallingsGraph.graph.tgt e))⁻¹ ∈ exSubgroup := by
  let a : FreeGroup (Fin 2) := FreeGroup.of 0
  let b : FreeGroup (Fin 2) := FreeGroup.of 1
  have hcomm : a * (b * (a⁻¹ * b⁻¹)) ∈ exSubgroup := by
    have h : a * b * a⁻¹ * b⁻¹ ∈ exSubgroup := Subgroup.subset_closure (by simp [a, b])
    rwa [mul_assoc, mul_assoc] at h
  have hcomm_inv : b * (a * (b⁻¹ * a⁻¹)) ∈ exSubgroup := by
    convert Subgroup.inv_mem exSubgroup hcomm using 1; simp [mul_assoc, mul_inv_rev]
  have hb4 : b * (b * (b * b)) ∈ exSubgroup := by
    have h : b ^ 4 ∈ exSubgroup := Subgroup.subset_closure (by simp [b])
    rwa [pow_succ, pow_succ, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc, mul_assoc] at h
  have hb4_inv : b⁻¹ * (b⁻¹ * (b⁻¹ * b⁻¹)) ∈ exSubgroup := by
    convert Subgroup.inv_mem exSubgroup hb4 using 1; simp [mul_assoc, mul_inv_rev]
  have ha3 : a * (a * a) ∈ exSubgroup := by
    have h : a ^ 3 ∈ exSubgroup := Subgroup.subset_closure (by simp [a])
    rwa [pow_succ, pow_succ, pow_succ, pow_zero, one_mul, mul_assoc] at h
  have ha3_inv : a⁻¹ * (a⁻¹ * a⁻¹) ∈ exSubgroup := by
    convert Subgroup.inv_mem exSubgroup ha3 using 1; simp [mul_assoc, mul_inv_rev]
  obtain ⟨hof0, hof0_inv, hof1, hof1_inv⟩ := ex_of_mk
  change ∀ k : Fin 18, exPot (exStallingsGraph.graph.src (exAr k)) *
    FreeGroup.mk [exStallingsGraph.label (exAr k)] *
    (exPot (exStallingsGraph.graph.tgt (exAr k)))⁻¹ ∈ exSubgroup
  intro k
  rw [exStallingsGraph_src_ar, exStallingsGraph_tgt_ar, exStallingsGraph_label_ar]
  fin_cases k <;>
    simp [a, b, exPot, exV, exDartSrc, exDartRev, exDartLabel, hof0, hof0_inv, hof1, hof1_inv,
      pow_succ, pow_zero, mul_assoc, ha3, ha3_inv, hb4, hb4_inv, hcomm, hcomm_inv]
private lemma exPath_pot_mem {u v : exStallingsGraph.graph.V}
    (p : exStallingsGraph.graph.Path u v) :
    exPot u * exStallingsGraph.read p * (exPot v)⁻¹ ∈ exSubgroup := by
  induction p with
  | nil => rw [exStallingsGraph.read_nil, mul_one, mul_inv_cancel]; exact Subgroup.one_mem _
  | @cons b c p e ih =>
    have hdart := exDart_pot_mem e.1
    rw [e.2.1, e.2.2] at hdart; rw [exStallingsGraph.read_cons]
    convert Subgroup.mul_mem exSubgroup ih hdart using 1; simp [mul_assoc]
private lemma exCycle_reads :
    exStallingsGraph.read exCycleComm =
      1 * FreeGroup.mk [exDartLabel 0] * FreeGroup.mk [exDartLabel 14] *
        FreeGroup.mk [exDartLabel 17] * FreeGroup.mk [exDartLabel 7] ∧
    exStallingsGraph.read exCycleB =
      1 * FreeGroup.mk [exDartLabel 6] * FreeGroup.mk [exDartLabel 8] *
        FreeGroup.mk [exDartLabel 10] * FreeGroup.mk [exDartLabel 12] ∧
    exStallingsGraph.read exCycleA =
      1 * FreeGroup.mk [exDartLabel 0] * FreeGroup.mk [exDartLabel 2] *
        FreeGroup.mk [exDartLabel 4] :=
  ⟨by dsimp only [exCycleComm, exV0]; rw [StallingsGraph.read_cons, StallingsGraph.read_cons,
      StallingsGraph.read_cons, StallingsGraph.read_cons, StallingsGraph.read_nil]; rfl,
   by dsimp only [exCycleB, exV0]; rw [StallingsGraph.read_cons, StallingsGraph.read_cons,
      StallingsGraph.read_cons, StallingsGraph.read_cons, StallingsGraph.read_nil]; rfl,
   by dsimp only [exCycleA, exV0]; rw [StallingsGraph.read_cons, StallingsGraph.read_cons,
      StallingsGraph.read_cons, StallingsGraph.read_nil]; rfl⟩

/-- The subgroup accepted at base vertex `0` by `exStallingsGraph` equals `exSubgroup`. -/
theorem exStallingsGraph_subgroup :
    exStallingsGraph.subgroup exStallingsGraph.base = exSubgroup := by
  obtain ⟨hrA, _, hrB, _, hrC, _⟩ := exCycles_isReduced
  obtain ⟨hof0, hof0_inv, hof1, hof1_inv⟩ := ex_of_mk
  obtain ⟨hreadC, hreadB, hreadA⟩ := exCycle_reads
  apply le_antisymm
  · intro g hg; rw [exStallingsGraph.mem_subgroup_iff_exists_reduced_path] at hg
    obtain ⟨p, _, rfl⟩ := hg; simpa [exStallingsGraph, exPot, exV] using exPath_pot_mem p
  · rw [exSubgroup, Subgroup.closure_le]
    intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · change _ ∈ exStallingsGraph.subgroup exStallingsGraph.base
      rw [exStallingsGraph.mem_subgroup_iff_exists_reduced_path]
      exact ⟨exCycleComm, hrC, by
        rw [hreadC]; simp [exDartLabel, hof0, hof0_inv, hof1, hof1_inv, mul_assoc]⟩
    · change _ ∈ exStallingsGraph.subgroup exStallingsGraph.base
      rw [exStallingsGraph.mem_subgroup_iff_exists_reduced_path]
      exact ⟨exCycleB, hrB, by rw [hreadB]; simp [exDartLabel, hof1, pow_succ, pow_zero, mul_assoc]⟩
    · change _ ∈ exStallingsGraph.subgroup exStallingsGraph.base
      rw [exStallingsGraph.mem_subgroup_iff_exists_reduced_path]
      exact ⟨exCycleA, hrA, by rw [hreadA]; simp [exDartLabel, hof0, pow_succ, pow_zero, mul_assoc]⟩
private def exStep (verts : List (Fin 7)) (l : Fin 2 × Bool) : List (Fin 7) :=
  (List.finRange 7).filter fun w =>
    verts.any fun v => (List.finRange 18).any fun e =>
      exDartSrc e == v && exDartSrc (exDartRev e) == w && exDartLabel e == l
private def exCanTrace : List (Fin 7) → List (Fin 2 × Bool) → List (Fin 7)
  | verts, [] => verts
  | verts, l :: ls => exCanTrace (exStep verts l) ls
private lemma exCanTrace_append (verts : List (Fin 7)) (w₁ w₂ : List (Fin 2 × Bool)) :
    exCanTrace verts (w₁ ++ w₂) = exCanTrace (exCanTrace verts w₁) w₂ := by
  induction w₁ generalizing verts with | nil => rfl | cons l ls ih => exact ih (exStep verts l)
private lemma mem_exStep_of_dart {verts : List (Fin 7)} (e : Fin 18) (hv : exDartSrc e ∈ verts) :
    exDartSrc (exDartRev e) ∈ exStep verts (exDartLabel e) := by
  simp only [exStep, List.mem_filter, List.mem_finRange, true_and, List.any_eq_true,
    Bool.and_eq_true, beq_iff_eq]
  exact ⟨exDartSrc e, hv, e, ⟨rfl, rfl⟩, rfl⟩
private lemma exCanTrace_mem {u w : exStallingsGraph.graph.V} (q : exStallingsGraph.graph.Path u w)
    (verts : List (Fin 7)) (hu : exV u ∈ verts) :
    exV w ∈ exCanTrace verts (exStallingsGraph.word q) := by
  induction q with
  | nil => rw [exStallingsGraph.word_nil]; exact hu
  | @cons b c q e ih =>
    rw [exStallingsGraph.word_cons, exCanTrace_append, exStallingsGraph_label]
    dsimp only [exCanTrace]
    have hsrc : exDartSrc e.1 = exV b := e.2.1
    have htgt : exDartSrc (exDartRev e.1) = exV c := e.2.2
    rw [← htgt]; exact mem_exStep_of_dart e.1 (hsrc ▸ ih)
private lemma exKiller_toWord :
    ((FreeGroup.of (0 : Fin 2))⁻¹ * FreeGroup.of 1 * (FreeGroup.of 0) ^ 2).toWord =
      [(0, false), (1, true), (0, true), (0, true)] := by decide

/-- **Example A.3 (`\label{E:killer}`), part 1**: The reduced word `a⁻¹ b a²` is a killer word
for `exSubgroup = ⟨a b a⁻¹ b⁻¹, b⁴, a³⟩ ≤ FreeGroup (Fin 2)`. -/
theorem isKillerWord_ex :
    let a : FreeGroup (Fin 2) := FreeGroup.of 0
    let b : FreeGroup (Fin 2) := FreeGroup.of 1
    IsKillerWord exSubgroup (a⁻¹ * b * a ^ 2) := by
  dsimp only; have hword := exKiller_toWord
  refine ⟨fun h1 => by rw [h1, FreeGroup.toWord_one] at hword; simp at hword, fun g hg hinfx => ?_⟩
  rw [← exStallingsGraph_subgroup, exStallingsGraph.mem_subgroup_iff_exists_reduced_path] at hg
  obtain ⟨γ, hγ_red, hγ_read⟩ := hg
  have hg_word : g.toWord = exStallingsGraph.word γ :=
    hγ_read ▸ exStallingsGraph_isFolded.toWord_read_eq_word exStallingsGraph γ hγ_red
  rw [hword, hg_word] at hinfx; obtain ⟨pref, suff, hγ_word⟩ := hinfx
  have hlen_ge : pref.length + 4 ≤ γ.length := by
    rw [← word_length_eq exStallingsGraph γ, ← hγ_word]; simp [List.length_append]
  obtain ⟨u, γ₁, γ_rest, hγ₁, hlen₁⟩ := path_split_at γ pref.length (by omega)
  obtain ⟨w, γ_mid, γ₂, hγ₂, hlen_mid⟩ := path_split_at γ_rest 4 (by
    have := congrArg Quiver.Path.length hγ₁; simp [hlen₁] at this; omega)
  rw [hγ₁, hγ₂, exStallingsGraph.word_comp, exStallingsGraph.word_comp] at hγ_word
  have hrest : [(0, false), (1, true), (0, true), (0, true)] ++ suff =
      exStallingsGraph.word γ_mid ++ exStallingsGraph.word γ₂ :=
    (List.append_inj (by simpa [List.append_assoc] using hγ_word)
      (by simp [hlen₁] : pref.length = (exStallingsGraph.word γ₁).length)).2
  have hmid_word : [(0, false), (1, true), (0, true), (0, true)] = exStallingsGraph.word γ_mid :=
    (List.append_inj hrest (by simp [hlen_mid] : (4 : ℕ) = (exStallingsGraph.word γ_mid).length)).1
  have hmem := exCanTrace_mem γ_mid (List.finRange 7) (List.mem_finRange (exV u))
  rw [← hmid_word, (by decide : exCanTrace (List.finRange 7)
    [(0, false), (1, true), (0, true), (0, true)] = [])] at hmem
  simp at hmem

/-- **Example A.3 (`\label{E:killer}`), part 2**: Multiplying `a⁻¹ b a²` on the right by `b`
produces a cyclically reduced killer word `a⁻¹ b a² b` for `exSubgroup`. -/
theorem isKillerWord_ex_cyclicallyReduced :
    let a : FreeGroup (Fin 2) := FreeGroup.of 0
    let b : FreeGroup (Fin 2) := FreeGroup.of 1
    IsKillerWord exSubgroup (a⁻¹ * b * a ^ 2 * b) ∧
      FreeGroup.IsCyclicallyReduced (a⁻¹ * b * a ^ 2 * b).toWord := by
  dsimp only
  have hword2 : ((FreeGroup.of (0 : Fin 2))⁻¹ * FreeGroup.of 1 *
      (FreeGroup.of 0) ^ 2 * FreeGroup.of 1).toWord =
      [(0, false), (1, true), (0, true), (0, true), (1, true)] := by decide
  refine ⟨⟨fun h1 => by rw [h1, FreeGroup.toWord_one] at hword2; simp at hword2,
    fun g hg hinfx => ?_⟩, ?_⟩
  · apply isKillerWord_ex.2 g hg; rw [exKiller_toWord]; rw [hword2] at hinfx
    exact List.IsInfix.trans ⟨[], [(1, true)], rfl⟩ hinfx
  · rw [hword2, FreeGroup.isCyclicallyReduced_iff]; simp [FreeGroup.IsReduced]

end ExampleA3

end Papers.arxiv_2407_18027
