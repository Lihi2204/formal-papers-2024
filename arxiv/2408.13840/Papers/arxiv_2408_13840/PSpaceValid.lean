module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Marcin Kozik, Florent
   Madelaine, Barnaby Martin, Michal Wrona, "Model-checking positive equality free logic on a
   fixed structure (direttissima)", arXiv:2408.13840, https://arxiv.org/abs/2408.13840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13840.PSpaceTypes
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF
import CslibFrontier.Computability.Complexity.Classes.Space.TQBF.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeNatFrontends
import Mathlib.Data.Fintype.Pi

/-!
# Stepwise Extension Guards and Polytime Compilation for `prop:in-Pspace`

Defines the equality/relation QBF variables (`fbEqVar`, `fbRelVar`), stepwise validity guards
(`fbValidExt`), semantic extension soundness (`fbValidExt_iff_exists_ext`), and polynomial-time
computability of the guard builders used in `PSpace.lean`.
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Logic.PL Cslib.Complexity Turing.MultiTapeTM

section FinitelyBoundedValid

/-- Symmetric equality atom between variables `u, w < q`. -/
@[expose] def fbEqAtom (q u w : ℕ) : QBF ℕ :=
  if u = w then QBF.top else if u < w then QBF.var (fbEqVar q u w) else QBF.var (fbEqVar q w u)

/-- Relation atom for `L₀`-relation `idx` on tuple `xs` (constants for `0`-ary relations). -/
@[expose] def fbRelAtom {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool) (q : ℕ) (idx : Fin v₀.count) (xs : List ℕ) : QBF ℕ :=
  if (v₀.symbol idx).1 = 0 then
    if zeroVal idx then QBF.top else QBF.bot
  else
    QBF.var (fbRelVar (maxArity v₀) q idx.1 (v₀.symbol idx).1 xs)


@[simp] theorem fbEqAtom_self (q u : ℕ) : fbEqAtom q u u = QBF.top := by
  simp [fbEqAtom]

theorem fbEqAtom_of_lt {q u w : ℕ} (h : u < w) :
    fbEqAtom q u w = QBF.var (fbEqVar q u w) := by
  simp [fbEqAtom, Nat.ne_of_lt h, h]

theorem fbEqAtom_of_gt {q u w : ℕ} (h : w < u) :
    fbEqAtom q u w = QBF.var (fbEqVar q w u) := by
  simp [fbEqAtom, Nat.ne_of_gt h, Nat.not_lt_of_gt h]

theorem fbRelAtom_of_arity_zero {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool) (q : ℕ) {idx : Fin v₀.count}
    (h0 : (v₀.symbol idx).1 = 0) (xs : List ℕ) :
    fbRelAtom v₀ zeroVal q idx xs = if zeroVal idx then QBF.top else QBF.bot := by
  simp [fbRelAtom, h0]

theorem fbRelAtom_of_arity_pos {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool) (q : ℕ) {idx : Fin v₀.count}
    (h0 : (v₀.symbol idx).1 ≠ 0) (xs : List ℕ) :
    fbRelAtom v₀ zeroVal q idx xs =
      QBF.var (fbRelVar (maxArity v₀) q idx.1 (v₀.symbol idx).1 xs) := by
  simp [fbRelAtom, h0]

/-- Variables introduced at quantifier step `i < q`. -/
@[expose] def fbVarsAt {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀) (q i : ℕ) : List ℕ :=
  ((List.range i).map fun j => fbEqVar q j i) ++
    (List.finRange v₀.count).flatMap fun idx =>
      if (v₀.symbol idx).1 = 0 then []
      else (tuplesWithMax i (v₀.symbol idx).1).map fun xs =>
        fbRelVar (maxArity v₀) q idx.1 (v₀.symbol idx).1 xs

/-- Membership characterization for `fbVarsAt`. -/
theorem mem_fbVarsAt {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀) {q i z : ℕ} :
    z ∈ fbVarsAt v₀ q i ↔
      (∃ j < i, z = fbEqVar q j i) ∨
      ∃ idx : Fin v₀.count, (v₀.symbol idx).1 ≠ 0 ∧
        ∃ xs ∈ tuplesWithMax i (v₀.symbol idx).1,
          z = fbRelVar (maxArity v₀) q idx.1 (v₀.symbol idx).1 xs := by
  simp only [fbVarsAt, List.mem_append, List.mem_map, List.mem_range, List.mem_flatMap,
    List.mem_finRange, true_and]
  constructor
  · rintro (⟨j, hj, rfl⟩ | ⟨idx, h⟩)
    · exact Or.inl ⟨j, hj, rfl⟩
    · split_ifs at h with ha
      · simp at h
      · rw [List.mem_map] at h
        obtain ⟨xs, hxs, rfl⟩ := h
        exact Or.inr ⟨idx, ha, xs, hxs, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨idx, ha, xs, hxs, rfl⟩)
    · exact Or.inl ⟨j, hj, rfl⟩
    · refine Or.inr ⟨idx, ?_⟩
      simp only [ha, ↓reduceIte, List.mem_map]
      exact ⟨xs, hxs, rfl⟩

/-- Transitivity guard for equality bits introduced at step `i`. -/
@[expose] def fbValidEq (q i : ℕ) : QBF ℕ :=
  QBF.conj ((List.range i).flatMap fun j₁ =>
    (List.range j₁).flatMap fun j₂ =>
      [QBF.imp (QBF.var (fbEqVar q j₂ j₁))
          (QBF.iff (QBF.var (fbEqVar q j₂ i)) (QBF.var (fbEqVar q j₁ i))),
       QBF.imp (QBF.and (QBF.var (fbEqVar q j₂ i)) (QBF.var (fbEqVar q j₁ i)))
          (QBF.var (fbEqVar q j₂ j₁))])

/-- Congruence guard for `eq(j, i)` (`j < i`) on relation tuples involving `i`. -/
@[expose] def fbValidCongNew {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool) (q i : ℕ) : QBF ℕ :=
  QBF.conj ((List.range i).flatMap fun j =>
    (List.finRange v₀.count).flatMap fun idx =>
      if (v₀.symbol idx).1 = 0 then []
      else (tuplesWithMax i (v₀.symbol idx).1).map fun xs =>
        QBF.imp (QBF.var (fbEqVar q j i))
          (QBF.iff (fbRelAtom v₀ zeroVal q idx xs)
            (fbRelAtom v₀ zeroVal q idx (xs.map fun x => if x = i then j else x))))

/-- Congruence guard for `eq(j₂, j₁)` (`j₂ < j₁ < i`) on relation tuples involving `i`. -/
@[expose] def fbValidCongOld {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool) (q i : ℕ) : QBF ℕ :=
  QBF.conj ((List.range i).flatMap fun j₁ =>
    (List.range j₁).flatMap fun j₂ =>
      (List.finRange v₀.count).flatMap fun idx =>
        if (v₀.symbol idx).1 = 0 then []
        else (tuplesWithMax i (v₀.symbol idx).1).map fun xs =>
          QBF.imp (QBF.var (fbEqVar q j₂ j₁))
            (QBF.iff (fbRelAtom v₀ zeroVal q idx xs)
              (fbRelAtom v₀ zeroVal q idx (xs.map fun x => if x = j₁ then j₂ else x))))

/-- Fixed finite description of a forbidden finite `L₀`-structure `S` on `Fin n`. -/
@[expose] noncomputable def fbForbGuard {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool)
    (n : ℕ) (SRel : ∀ idx : Fin v₀.count, (Fin (v₀.symbol idx).1 → Fin n) → Bool)
    (q : ℕ) (g : List ℕ) : QBF ℕ :=
  let pairs := (List.range n).flatMap fun w =>
    (List.range w).map fun u => QBF.not (fbEqAtom q (g.getD u 0) (g.getD w 0))
  let rels := (List.finRange v₀.count).flatMap fun idx =>
    ((Finset.univ : Finset (Fin (v₀.symbol idx).1 → Fin n)).toList).map fun t =>
      QBF.iff (fbRelAtom v₀ zeroVal q idx (List.ofFn fun p => g.getD (t p).1 0))
        (if SRel idx t then QBF.top else QBF.bot)
  QBF.not (QBF.and (QBF.conj pairs) (QBF.conj rels))

/-- Forbidden-substructure guard at step `i` for a finite family `(m, nf, SRel)`. -/
@[expose] noncomputable def fbValidForb {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool)
    (m : ℕ) (nf : Fin m → ℕ)
    (SRel : ∀ f : Fin m, ∀ idx : Fin v₀.count, (Fin (v₀.symbol idx).1 → Fin (nf f)) → Bool)
    (q i : ℕ) : QBF ℕ :=
  QBF.conj ((List.finRange m).flatMap fun f =>
    if nf f = 0 then []
    else (tuplesWithMax i (nf f)).map fun g => fbForbGuard v₀ zeroVal (nf f) (SRel f) q g)

/-- Full validity guard at quantifier step `i < q`. -/
@[expose] noncomputable def fbValidExt {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool)
    (m : ℕ) (nf : Fin m → ℕ)
    (SRel : ∀ f : Fin m, ∀ idx : Fin v₀.count, (Fin (v₀.symbol idx).1 → Fin (nf f)) → Bool)
    (q i : ℕ) : QBF ℕ :=
  QBF.and (fbValidEq q i)
    (QBF.and (QBF.and (fbValidCongNew v₀ zeroVal q i) (fbValidCongOld v₀ zeroVal q i))
      (fbValidForb v₀ zeroVal m nf SRel q i))


/-- Realization invariant: assignment `σ` matches tuple `a : Fin i → M` on all equality and
relation variables with entries `< i`. -/
@[expose] def MatchesPrefix {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool) {M : Type*} [L₀.Structure M]
    (q i : ℕ) (σ : ℕ → Bool) (a : Fin i → M) : Prop :=
  (∀ u w : Fin i, (fbEqAtom q u.1 w.1).eval σ = true ↔ a u = a w) ∧
  (∀ (idx : Fin v₀.count) (t : Fin (v₀.symbol idx).1 → Fin i),
    (fbRelAtom v₀ zeroVal q idx (List.ofFn fun p => (t p).1)).eval σ = true ↔
      Structure.RelMap (v₀.symbol idx).2 (a ∘ t))

/-- Free variables of `fbEqAtom` belong to `fbVarsAt` at steps `< k`. -/
theorem freeVars_fbEqAtom_subset {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    {q k u w : ℕ} (hu : u < k) (hw : w < k) :
    ∀ z ∈ (fbEqAtom q u w).freeVars, ∃ j < k, z ∈ fbVarsAt v₀ q j := by
  intro z hz
  unfold fbEqAtom at hz
  split_ifs at hz with h1 h2
  · simp at hz
  · rw [QBF.freeVars_var, Finset.mem_singleton] at hz
    exact ⟨w, hw, (mem_fbVarsAt v₀).mpr (Or.inl ⟨u, h2, hz⟩)⟩
  · rw [QBF.freeVars_var, Finset.mem_singleton] at hz
    exact ⟨u, hu, (mem_fbVarsAt v₀).mpr (Or.inl ⟨w, by omega, hz⟩)⟩

/-- Free variables of `fbRelAtom` belong to `fbVarsAt` at steps `< k`. -/
theorem freeVars_fbRelAtom_subset {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool) {q k : ℕ} {idx : Fin v₀.count} {xs : List ℕ}
    (hlen : xs.length = (v₀.symbol idx).1) (hlt : ∀ x ∈ xs, x < k) :
    ∀ z ∈ (fbRelAtom v₀ zeroVal q idx xs).freeVars, ∃ j < k, z ∈ fbVarsAt v₀ q j := by
  intro z hz
  by_cases h0 : (v₀.symbol idx).1 = 0
  · simp only [fbRelAtom, h0, ↓reduceIte] at hz
    split_ifs at hz <;> simp at hz
  · simp only [fbRelAtom, h0, ↓reduceIte, QBF.freeVars_var, Finset.mem_singleton] at hz
    have hne : xs ≠ [] := fun h => h0 (by rw [← hlen, h]; rfl)
    obtain ⟨m, hm_mem, hm_max⟩ : ∃ m ∈ xs, ∀ x ∈ xs, x ≤ m := by
      have hne_fs : xs.toFinset.Nonempty := by
        cases xs with
        | nil => exact absurd rfl hne
        | cons a _ => exact ⟨a, by simp⟩
      refine ⟨xs.toFinset.max' hne_fs, List.mem_toFinset.mp (Finset.max'_mem _ hne_fs), ?_⟩
      intro x hx
      exact Finset.le_max' _ x (List.mem_toFinset.mpr hx)
    refine ⟨m, hlt m hm_mem, (mem_fbVarsAt v₀).mpr (Or.inr ⟨idx, h0, xs, ?_, hz⟩)⟩
    exact mem_tuplesWithMax.mpr ⟨hlen, hm_max, hm_mem⟩

/-- Free variables of `fbValidExt` belong to `fbVarsAt` at steps `≤ i`. -/
theorem freeVars_fbValidExt_subset {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool) (m : ℕ) (nf : Fin m → ℕ)
    (SRel : ∀ f : Fin m, ∀ idx : Fin v₀.count, (Fin (v₀.symbol idx).1 → Fin (nf f)) → Bool)
    {q i : ℕ} :
    ∀ z ∈ (fbValidExt v₀ zeroVal m nf SRel q i).freeVars,
      ∃ j < i + 1, z ∈ fbVarsAt v₀ q j := by
  intro z hz
  simp only [fbValidExt, QBF.freeVars_and, Finset.mem_union] at hz
  rcases hz with hEq | hRest
  · rw [fbValidEq, QBF.mem_freeVars_conj] at hEq
    obtain ⟨φ, hφ, hz⟩ := hEq
    rw [List.mem_flatMap] at hφ; obtain ⟨j₁, hj₁, hφ⟩ := hφ; rw [List.mem_range] at hj₁
    rw [List.mem_flatMap] at hφ; obtain ⟨j₂, hj₂, hφ⟩ := hφ; rw [List.mem_range] at hj₂
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hφ
    rcases hφ with rfl | rfl <;>
      simp only [QBF.freeVars_imp, QBF.freeVars_iff, QBF.freeVars_and, QBF.freeVars_var,
        Finset.mem_union, Finset.mem_singleton] at hz
    · rcases hz with rfl | rfl | rfl
      · exact ⟨j₁, by omega, (mem_fbVarsAt v₀).mpr (Or.inl ⟨j₂, hj₂, rfl⟩)⟩
      · exact ⟨i, Nat.lt_succ_self i, (mem_fbVarsAt v₀).mpr (Or.inl ⟨j₂, by omega, rfl⟩)⟩
      · exact ⟨i, Nat.lt_succ_self i, (mem_fbVarsAt v₀).mpr (Or.inl ⟨j₁, hj₁, rfl⟩)⟩
    · rcases hz with (rfl | rfl) | rfl
      · exact ⟨i, Nat.lt_succ_self i, (mem_fbVarsAt v₀).mpr (Or.inl ⟨j₂, by omega, rfl⟩)⟩
      · exact ⟨i, Nat.lt_succ_self i, (mem_fbVarsAt v₀).mpr (Or.inl ⟨j₁, hj₁, rfl⟩)⟩
      · exact ⟨j₁, by omega, (mem_fbVarsAt v₀).mpr (Or.inl ⟨j₂, hj₂, rfl⟩)⟩
  · rcases hRest with (hC1 | hC2) | hForb
    · rw [fbValidCongNew, QBF.mem_freeVars_conj] at hC1
      obtain ⟨φ, hφ, hz⟩ := hC1
      rw [List.mem_flatMap] at hφ; obtain ⟨j, hj, hφ⟩ := hφ; rw [List.mem_range] at hj
      rw [List.mem_flatMap] at hφ; obtain ⟨idx, _, hφ⟩ := hφ
      split_ifs at hφ with h0
      · simp at hφ
      · rw [List.mem_map] at hφ; obtain ⟨xs, hxs, rfl⟩ := hφ
        obtain ⟨hl, hle, _⟩ := mem_tuplesWithMax.mp hxs
        simp only [QBF.freeVars_imp, QBF.freeVars_iff, QBF.freeVars_var, Finset.mem_union,
          Finset.mem_singleton] at hz
        rcases hz with rfl | hz1 | hz2
        · exact ⟨i, Nat.lt_succ_self i, (mem_fbVarsAt v₀).mpr (Or.inl ⟨j, hj, rfl⟩)⟩
        · exact freeVars_fbRelAtom_subset v₀ zeroVal hl (fun x hx => by have := hle x hx; omega) z
            hz1
        · refine freeVars_fbRelAtom_subset v₀ zeroVal (by simp [hl]) (fun x hx => ?_) z hz2
          rw [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
          have := hle y hy; split_ifs <;> omega
    · rw [fbValidCongOld, QBF.mem_freeVars_conj] at hC2
      obtain ⟨φ, hφ, hz⟩ := hC2
      rw [List.mem_flatMap] at hφ; obtain ⟨j₁, hj₁, hφ⟩ := hφ; rw [List.mem_range] at hj₁
      rw [List.mem_flatMap] at hφ; obtain ⟨j₂, hj₂, hφ⟩ := hφ; rw [List.mem_range] at hj₂
      rw [List.mem_flatMap] at hφ; obtain ⟨idx, _, hφ⟩ := hφ
      split_ifs at hφ with h0
      · simp at hφ
      · rw [List.mem_map] at hφ; obtain ⟨xs, hxs, rfl⟩ := hφ
        obtain ⟨hl, hle, _⟩ := mem_tuplesWithMax.mp hxs
        simp only [QBF.freeVars_imp, QBF.freeVars_iff, QBF.freeVars_var, Finset.mem_union,
          Finset.mem_singleton] at hz
        rcases hz with rfl | hz1 | hz2
        · exact ⟨j₁, by omega, (mem_fbVarsAt v₀).mpr (Or.inl ⟨j₂, hj₂, rfl⟩)⟩
        · exact freeVars_fbRelAtom_subset v₀ zeroVal hl (fun x hx => by have := hle x hx; omega) z
            hz1
        · refine freeVars_fbRelAtom_subset v₀ zeroVal (by simp [hl]) (fun x hx => ?_) z hz2
          rw [List.mem_map] at hx; obtain ⟨y, hy, rfl⟩ := hx
          have := hle y hy; split_ifs <;> omega
    · rw [fbValidForb, QBF.mem_freeVars_conj] at hForb
      obtain ⟨φ, hφ, hz⟩ := hForb
      rw [List.mem_flatMap] at hφ; obtain ⟨f, _, hφ⟩ := hφ
      split_ifs at hφ with h0
      · simp at hφ
      · rw [List.mem_map] at hφ; obtain ⟨g, hg, rfl⟩ := hφ
        obtain ⟨hl, hle, _⟩ := mem_tuplesWithMax.mp hg
        have hgget : ∀ u < nf f, g.getD u 0 < i + 1 := fun u hu => by
          have hlt : u < g.length := by omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
          have := hle g[u] (List.getElem_mem hlt); omega
        simp only [fbForbGuard, QBF.freeVars_not, QBF.freeVars_and, Finset.mem_union] at hz
        rcases hz with hp | hr
        · rw [QBF.mem_freeVars_conj] at hp
          obtain ⟨ψ, hψ, hz⟩ := hp
          rw [List.mem_flatMap] at hψ; obtain ⟨w, hw, hψ⟩ := hψ; rw [List.mem_range] at hw
          rw [List.mem_map] at hψ; obtain ⟨u, hu, rfl⟩ := hψ; rw [List.mem_range] at hu
          rw [QBF.freeVars_not] at hz
          exact freeVars_fbEqAtom_subset v₀ (hgget u (by omega)) (hgget w hw) z hz
        · rw [QBF.mem_freeVars_conj] at hr
          obtain ⟨ψ, hψ, hz⟩ := hr
          rw [List.mem_flatMap] at hψ; obtain ⟨idx, _, hψ⟩ := hψ
          rw [List.mem_map] at hψ; obtain ⟨t, _, rfl⟩ := hψ
          rw [QBF.freeVars_iff, Finset.mem_union] at hz
          rcases hz with hz | hz
          · refine freeVars_fbRelAtom_subset v₀ zeroVal (by simp) (fun x hx => ?_) z hz
            rw [List.mem_ofFn] at hx; obtain ⟨p, rfl⟩ := hx
            exact hgget (t p).1 (t p).2
          · split_ifs at hz <;> simp at hz

/-- Soundness and completeness of the step-`i` extension guard `fbValidExt`. -/
theorem fbValidExt_iff_exists_ext {L₀ : Language.{0, 0}} [L₀.IsRelational]
    (v₀ : Vocabulary L₀) {zeroVal : Fin v₀.count → Bool} {M : Type*} [L₀.Structure M]
    (hzero : ∀ idx : Fin v₀.count, (h0 : (v₀.symbol idx).1 = 0) →
      (zeroVal idx = true ↔
        Structure.RelMap (M := M) (v₀.symbol idx).2 (fun p => Fin.elim0 (h0 ▸ p))))
    (m : ℕ) (nf : Fin m → ℕ) (Sf : ∀ f : Fin m, L₀.Structure (Fin (nf f)))
    (SRel : ∀ f : Fin m, ∀ idx : Fin v₀.count, (Fin (v₀.symbol idx).1 → Fin (nf f)) → Bool)
    (hSRel : ∀ f idx t, SRel f idx t = true ↔ @Structure.RelMap L₀ _ (Sf f) _ (v₀.symbol idx).2 t)
    (hfb : ∀ (k : ℕ) (T : L₀.Structure (Fin k)),
      (let _ := T; Nonempty (Fin k ↪[L₀] M)) ↔
        ∀ f : Fin m, let _ := Sf f; let _ := T; IsEmpty (Fin (nf f) ↪[L₀] Fin k))
    (hhom : L₀.IsUltrahomogeneous M)
    {q i : ℕ} {σ : ℕ → Bool} {a : Fin i → M}
    (hmatch : MatchesPrefix v₀ zeroVal q i σ a) :
    (fbValidExt v₀ zeroVal m nf SRel q i).eval σ = true ↔
      ∃ x : M, MatchesPrefix v₀ zeroVal q (i + 1) σ (Fin.snoc a x) := by
  have hzeroAt : ∀ (idx : Fin v₀.count) (t : Fin (v₀.symbol idx).1 → Fin (i + 1)) (x : M),
      (v₀.symbol idx).1 = 0 →
      ((fbRelAtom v₀ zeroVal q idx (List.ofFn fun p => (t p).1)).eval σ = true ↔
        Structure.RelMap (v₀.symbol idx).2 (Fin.snoc a x ∘ t)) := by
    intro idx t x h0
    simp only [fbRelAtom, h0, ↓reduceIte]
    have hfun : Fin.snoc a x ∘ t = fun p => Fin.elim0 (h0 ▸ p) := by
      funext p; exact Fin.elim0 (h0 ▸ p)
    rw [hfun]
    cases hz : zeroVal idx <;> simp [← hzero idx h0, hz]
  constructor
  · intro hvalid
    simp only [fbValidExt, QBF.eval_and, Bool.and_eq_true] at hvalid
    obtain ⟨hEq, ⟨hCongNew, hCongOld⟩, hForb⟩ := hvalid
    by_cases hex : ∃ j : Fin i, σ (fbEqVar q j.1 i) = true
    · obtain ⟨j₀, hj₀⟩ := hex
      have hEqJ : ∀ w' : Fin i, σ (fbEqVar q w'.1 i) = true ↔ a w' = a j₀ := by
        intro w'
        rcases lt_trichotomy w'.1 j₀.1 with hlt' | heq' | hgt'
        · simp only [fbValidEq, QBF.eval_conj, List.all_eq_true, List.mem_flatMap,
            List.mem_range] at hEq
          have h1 := hEq _ ⟨j₀.1, j₀.2, w'.1, hlt', List.mem_cons_self⟩
          have h2 := hEq _ ⟨j₀.1, j₀.2, w'.1, hlt', List.mem_cons_of_mem _ List.mem_cons_self⟩
          simp only [QBF.eval_imp, QBF.eval_iff, QBF.eval_and, QBF.eval_var, Bool.or_eq_true,
            Bool.not_eq_true', beq_iff_eq] at h1 h2
          have hmw := hmatch.1 w' j₀
          have hwn : w'.1 ≠ j₀.1 := Nat.ne_of_lt hlt'
          simp only [fbEqAtom, hwn, hlt', ↓reduceIte, QBF.eval_var] at hmw
          constructor
          · intro hw
            have hbw : σ (fbEqVar q w'.1 j₀.1) = true := by
              rcases h2 with hbad | hok
              · simp [hw, hj₀] at hbad
              · exact hok
            exact hmw.mp hbw
          · intro haeq
            have hbw : σ (fbEqVar q w'.1 j₀.1) = true := hmw.mpr haeq
            rcases h1 with hbad | hok
            · rw [hbw] at hbad; exact Bool.noConfusion hbad
            · exact hok.trans hj₀
        · have hweq : w' = j₀ := Fin.ext heq'
          subst hweq; simp [hj₀]
        · simp only [fbValidEq, QBF.eval_conj, List.all_eq_true, List.mem_flatMap,
            List.mem_range] at hEq
          have h1 := hEq _ ⟨w'.1, w'.2, j₀.1, hgt', List.mem_cons_self⟩
          have h2 := hEq _ ⟨w'.1, w'.2, j₀.1, hgt', List.mem_cons_of_mem _ List.mem_cons_self⟩
          simp only [QBF.eval_imp, QBF.eval_iff, QBF.eval_and, QBF.eval_var, Bool.or_eq_true,
            Bool.not_eq_true', beq_iff_eq] at h1 h2
          have hmw := hmatch.1 j₀ w'
          have hwn : j₀.1 ≠ w'.1 := Nat.ne_of_lt hgt'
          simp only [fbEqAtom, hwn, hgt', ↓reduceIte, QBF.eval_var] at hmw
          constructor
          · intro hw
            have hbw : σ (fbEqVar q j₀.1 w'.1) = true := by
              rcases h2 with hbad | hok
              · simp [hj₀, hw] at hbad
              · exact hok
            exact (hmw.mp hbw).symm
          · intro haeq
            have hbw : σ (fbEqVar q j₀.1 w'.1) = true := hmw.mpr haeq.symm
            rcases h1 with hbad | hok
            · rw [hbw] at hbad; exact Bool.noConfusion hbad
            · exact hok.symm.trans hj₀
      refine ⟨a j₀, ?_, ?_⟩
      · intro u w
        refine Fin.lastCases ?_ (fun u' => ?_) u
        · refine Fin.lastCases ?_ (fun w' => ?_) w
          · simp [fbEqAtom, Fin.snoc_last]
          · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
            have hne : i ≠ w'.1 := Nat.ne_of_gt w'.2
            have hnotlt : ¬ i < w'.1 := Nat.not_lt_of_gt w'.2
            simp only [fbEqAtom, hne, hnotlt, ↓reduceIte, QBF.eval_var]
            exact (hEqJ w').trans eq_comm
        · refine Fin.lastCases ?_ (fun w' => ?_) w
          · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
            have hne : u'.1 ≠ i := Nat.ne_of_lt u'.2
            simp only [fbEqAtom, hne, u'.2, ↓reduceIte, QBF.eval_var]
            exact hEqJ u'
          · simpa [Fin.snoc_castSucc] using hmatch.1 u' w'
      · intro idx t
        by_cases h0 : (v₀.symbol idx).1 = 0
        · exact hzeroAt idx t (a j₀) h0
        · let t' : Fin (v₀.symbol idx).1 → Fin i := fun p =>
            if hpi : (t p).1 = i then j₀ else ⟨(t p).1, by have := (t p).2; omega⟩
          have hfun : Fin.snoc a (a j₀) ∘ t = a ∘ t' := by
            funext p
            dsimp only [Function.comp_def, t']
            split_ifs with hpi
            · rw [show t p = Fin.last i from Fin.ext hpi, Fin.snoc_last]
            · have htp : t p = Fin.castSucc ⟨(t p).1, by have := (t p).2; omega⟩ := Fin.ext rfl
              conv_lhs => rw [htp]
              simp only [Fin.snoc_castSucc]
          rw [hfun, ← hmatch.2 idx t']
          by_cases hhit : ∃ p, (t p).1 = i
          · obtain ⟨p₀, hp₀⟩ := hhit
            have hmem : (List.ofFn fun p => (t p).1) ∈ tuplesWithMax i (v₀.symbol idx).1 := by
              rw [mem_tuplesWithMax]
              refine ⟨by simp, fun x hx => ?_, ?_⟩
              · rw [List.mem_ofFn] at hx; obtain ⟨p, rfl⟩ := hx; have := (t p).2; omega
              · rw [List.mem_ofFn]; exact ⟨p₀, hp₀⟩
            simp only [fbValidCongNew, QBF.eval_conj, List.all_eq_true, List.mem_flatMap,
              List.mem_range, List.mem_finRange, true_and] at hCongNew
            have hci := hCongNew _ ⟨j₀.1, j₀.2, idx, by
              simp only [h0, ↓reduceIte, List.mem_map]
              exact ⟨List.ofFn fun p => (t p).1, hmem, rfl⟩⟩
            simp only [QBF.eval_imp, QBF.eval_iff, QBF.eval_var, Bool.or_eq_true,
              Bool.not_eq_true', beq_iff_eq] at hci
            rcases hci with hbad | hok
            · rw [hj₀] at hbad; exact Bool.noConfusion hbad
            · have hmap : (List.ofFn fun p => (t p).1).map (fun x => if x = i then j₀.1 else x) =
                  List.ofFn fun p => (t' p).1 := by
                rw [List.map_ofFn]; congr 1; funext p; dsimp only [Function.comp_def, t']
                split_ifs <;> rfl
              rw [hmap] at hok; rw [hok]
          · have hteq : (List.ofFn fun p => (t p).1) = List.ofFn fun p => (t' p).1 := by
              congr 1; funext p
              have hne : (t p).1 ≠ i := fun h => hhit ⟨p, h⟩
              simp [t', hne]
            rw [hteq]
    · push Not at hex
      have hneAll : ∀ j : Fin i, σ (fbEqVar q j.1 i) = false :=
        fun j => Bool.eq_false_iff.mpr (hex j)
      classical
      let reps : Finset (Fin i) :=
        Finset.univ.filter fun j : Fin i => ∀ j' : Fin i, j' < j → a j' ≠ a j
      set d := reps.card
      let eRep : Fin d ≃ reps := (Fintype.equivFinOfCardEq (Fintype.card_coe reps)).symm
      have hrepInj : Function.Injective (fun u : Fin d => a (eRep u).1) := by
        intro u₁ u₂ h
        by_contra hne
        rcases lt_or_gt_of_ne (fun he => hne (eRep.injective (Subtype.ext he))) with hlt | hlt
        · exact (Finset.mem_filter.mp (eRep u₂).2).2 (eRep u₁).1 hlt h
        · exact (Finset.mem_filter.mp (eRep u₁).2).2 (eRep u₂).1 hlt h.symm
      let minRepOf : Fin i → Fin d := fun j =>
        have hne : (Finset.univ.filter fun j' : Fin i => a j' = a j).Nonempty :=
          ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        let jmin := (Finset.univ.filter fun j' : Fin i => a j' = a j).min' hne
        have hmin_eq : a jmin = a j := (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2
        have hmin_rep : jmin ∈ reps := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, fun j' hj' hjeq => ?_⟩
          exact not_le_of_gt hj' (Finset.min'_le _ j'
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjeq.trans hmin_eq⟩))
        eRep.symm ⟨jmin, hmin_rep⟩
      have hminRep_eq : ∀ j : Fin i, a (eRep (minRepOf j)).1 = a j := by
        intro j
        dsimp only [minRepOf]
        rw [Equiv.apply_symm_apply]
        exact (Finset.mem_filter.mp
          (Finset.min'_mem (Finset.univ.filter fun j' : Fin i => a j' = a j)
            ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)).2
      have hminRep_le : ∀ j : Fin i, (eRep (minRepOf j)).1 ≤ j := by
        intro j
        dsimp only [minRepOf]
        rw [Equiv.apply_symm_apply]
        exact Finset.min'_le (Finset.univ.filter fun j' : Fin i => a j' = a j) j
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      let lift : Fin (d + 1) → Fin (i + 1) :=
        Fin.snoc (fun u : Fin d => (eRep u).1.castSucc) (Fin.last i)
      let T : L₀.Structure (Fin (d + 1)) :=
        { funMap := fun fn => IsEmpty.elim inferInstance fn
          RelMap := fun {n} r t =>
            let idx : Fin v₀.count := ⟨v₀.index ⟨n, r⟩, v₀.index_lt ⟨n, r⟩⟩
            if h0 : n = 0 then Structure.RelMap (M := M) r (fun p => Fin.elim0 (h0 ▸ p))
            else (fbRelAtom v₀ zeroVal q idx (List.ofFn fun p => (lift (t p)).1)).eval σ = true }
      have hTrel : ∀ (idx : Fin v₀.count) (t : Fin (v₀.symbol idx).1 → Fin (d + 1)),
          @Structure.RelMap L₀ _ T _ (v₀.symbol idx).2 t ↔
            (fbRelAtom v₀ zeroVal q idx (List.ofFn fun p => (lift (t p)).1)).eval σ = true := by
        intro idx t
        have hidx : (⟨v₀.index (v₀.symbol idx), v₀.index_lt (v₀.symbol idx)⟩ : Fin v₀.count) =
            idx :=
          Fin.ext (by simp [Vocabulary.index])
        change (let idx' : Fin v₀.count := ⟨v₀.index (v₀.symbol idx), v₀.index_lt (v₀.symbol idx)⟩
          if h0 : (v₀.symbol idx).1 = 0 then
            Structure.RelMap (M := M) (v₀.symbol idx).2 (fun p => Fin.elim0 (h0 ▸ p))
          else (fbRelAtom v₀ zeroVal q idx' (List.ofFn fun p => (lift (t p)).1)).eval σ = true) ↔ _
        by_cases h0 : (v₀.symbol idx).1 = 0
        · simp only [h0, ↓reduceDIte, fbRelAtom, ↓reduceIte]
          cases hz : zeroVal idx
          · simp only [Bool.false_eq_true, ↓reduceIte, QBF.eval_bot, iff_false]
            intro hr; exact Bool.noConfusion (hz.symm.trans ((hzero idx h0).mpr hr))
          · simp only [↓reduceIte, QBF.eval_top, iff_true]
            exact (hzero idx h0).mp hz
        · simp only [h0, ↓reduceDIte, hidx]
      have hTembed : let _ := T; Nonempty (Fin (d + 1) ↪[L₀] M) := by
        rw [hfb (d + 1) T]
        intro f
        refine ⟨fun h => ?_⟩
        by_cases hnf0 : nf f = 0
        · let _ := Sf f
          have h0emb : Nonempty (Fin (nf f) ↪[L₀] M) := by
            refine ⟨{
              toFun := fun u => Fin.elim0 (hnf0 ▸ u)
              inj' := fun u => Fin.elim0 (hnf0 ▸ u)
              map_fun' := fun fn => IsEmpty.elim inferInstance fn
              map_rel' := fun {n} r t => by
                by_cases hn0 : n = 0
                · have h1 := h.map_rel' r t
                  have h2 : (fun p : Fin n => (Fin.elim0 (hnf0 ▸ t p) : M)) =
                      fun p => Fin.elim0 (hn0 ▸ p) := by
                    funext p; exact Fin.elim0 (hn0 ▸ p)
                  change Structure.RelMap r (fun p => (Fin.elim0 (hnf0 ▸ t p) : M)) ↔ _
                  rw [h2]
                  change (if h0 : n = 0 then
                    Structure.RelMap (M := M) r (fun p => Fin.elim0 (h0 ▸ p))
                    else _) ↔ _ at h1
                  rw [dite_eq_left hn0] at h1
                  exact h1
                · exact Fin.elim0 (hnf0 ▸ t ⟨0, Nat.pos_of_ne_zero hn0⟩) }⟩
          exact ((hfb (nf f) (Sf f)).mp h0emb f).elim (Embedding.refl L₀ (Fin (nf f)))
        · by_cases hhit : ∃ u : Fin (nf f), h u = Fin.last d
          · obtain ⟨u₀, hu₀⟩ := hhit
            let gList : List ℕ := List.ofFn fun u : Fin (nf f) => (lift (h u)).1
            have hgMem : gList ∈ tuplesWithMax i (nf f) := by
              rw [mem_tuplesWithMax]
              refine ⟨by simp [gList], fun x hx => ?_, ?_⟩
              · rw [List.mem_ofFn] at hx; obtain ⟨u, rfl⟩ := hx; have := (lift (h u)).2; omega
              · rw [List.mem_ofFn]; exact ⟨u₀, by simp [lift, hu₀]⟩
            simp only [fbValidForb, QBF.eval_conj, List.all_eq_true, List.mem_flatMap,
              List.mem_finRange, true_and] at hForb
            have hfg := hForb _ ⟨f, by
              simp only [hnf0, ↓reduceIte, List.mem_map]
              exact ⟨gList, hgMem, rfl⟩⟩
            simp only [fbForbGuard, QBF.eval_not, QBF.eval_and, Bool.not_eq_true',
              Bool.and_eq_false_iff, QBF.eval_conj, List.all_eq_false] at hfg
            rcases hfg with hbadPairs | hbadRels
            · obtain ⟨φp, hφp, hfalse⟩ := hbadPairs
              rw [List.mem_flatMap] at hφp; obtain ⟨w, hw, hφp⟩ := hφp; rw [List.mem_range] at hw
              rw [List.mem_map] at hφp; obtain ⟨u, hu, rfl⟩ := hφp; rw [List.mem_range] at hu
              have hgu : gList.getD u 0 = (lift (h ⟨u, by omega⟩)).1 := by
                simp [gList, List.getD_eq_getElem?_getD, show u < nf f by omega]
              have hgw : gList.getD w 0 = (lift (h ⟨w, hw⟩)).1 := by
                simp [gList, List.getD_eq_getElem?_getD, hw]
              rw [hgu, hgw, QBF.eval_not] at hfalse
              replace hfalse : (fbEqAtom q (lift (h ⟨u, by omega⟩)).1
                  (lift (h ⟨w, hw⟩)).1).eval σ = true := by
                cases hb : (fbEqAtom q (lift (h ⟨u, by omega⟩)).1 (lift (h ⟨w, hw⟩)).1).eval σ
                · rw [hb] at hfalse; exact absurd rfl hfalse
                · rfl
              have hne_uw : (⟨u, by omega⟩ : Fin (nf f)) ≠ ⟨w, hw⟩ := by
                intro he; simp [Fin.ext_iff] at he; omega
              have hne_h : h ⟨u, by omega⟩ ≠ h ⟨w, hw⟩ := fun he => hne_uw (h.injective he)
              set huF := h ⟨u, by omega⟩
              set hwF := h ⟨w, hw⟩
              by_cases huL : huF = Fin.last d
              · by_cases hwL : hwF = Fin.last d
                · exact hne_h (huL.trans hwL.symm)
                · set w' : Fin d := ⟨hwF.1, by
                    have := hwF.2; have hne := Fin.val_ne_of_ne hwL; simp only [Fin.val_last] at hne
                    omega⟩
                  have hhw : hwF = w'.castSucc := Fin.ext rfl
                  have hlu : (lift huF).1 = i := by simp [lift, huL]
                  have hlw : (lift hwF).1 = (eRep w').1.1 := by simp [lift, hhw]
                  rw [hlu, hlw] at hfalse
                  have hlt : (eRep w').1.1 < i := (eRep w').1.2
                  have hne : i ≠ (eRep w').1.1 := Nat.ne_of_gt hlt
                  have hnotlt : ¬ i < (eRep w').1.1 := Nat.not_lt_of_gt hlt
                  simp only [fbEqAtom, hne, hnotlt, ↓reduceIte, QBF.eval_var] at hfalse
                  rw [hneAll (eRep w').1] at hfalse; exact Bool.noConfusion hfalse
              · set u' : Fin d := ⟨huF.1, by
                  have := huF.2; have hne := Fin.val_ne_of_ne huL; simp only [Fin.val_last] at hne
                  omega⟩
                have hhu : huF = u'.castSucc := Fin.ext rfl
                by_cases hwL : hwF = Fin.last d
                · have hlu : (lift huF).1 = (eRep u').1.1 := by simp [lift, hhu]
                  have hlw : (lift hwF).1 = i := by simp [lift, hwL]
                  rw [hlu, hlw] at hfalse
                  have hlt : (eRep u').1.1 < i := (eRep u').1.2
                  have hne : (eRep u').1.1 ≠ i := Nat.ne_of_lt hlt
                  simp only [fbEqAtom, hne, hlt, ↓reduceIte, QBF.eval_var] at hfalse
                  rw [hneAll (eRep u').1] at hfalse; exact Bool.noConfusion hfalse
                · set w' : Fin d := ⟨hwF.1, by
                    have := hwF.2; have hne := Fin.val_ne_of_ne hwL; simp only [Fin.val_last] at hne
                    omega⟩
                  have hhw : hwF = w'.castSucc := Fin.ext rfl
                  have hlu : (lift huF).1 = (eRep u').1.1 := by simp [lift, hhu]
                  have hlw : (lift hwF).1 = (eRep w').1.1 := by simp [lift, hhw]
                  rw [hlu, hlw] at hfalse
                  have haeq : a (eRep u').1 = a (eRep w').1 := (hmatch.1 _ _).mp hfalse
                  exact hne_h (by rw [hhu, hhw, hrepInj haeq])
            · obtain ⟨φr, hφr, hfalse⟩ := hbadRels
              rw [List.mem_flatMap] at hφr; obtain ⟨idx, _, hφr⟩ := hφr
              rw [List.mem_map] at hφr; obtain ⟨t, _, rfl⟩ := hφr
              have hlist : (List.ofFn fun p => gList.getD (t p).1 0) =
                  List.ofFn fun p => (lift (h (t p))).1 := by
                congr 1; funext p; simp [gList, List.getD_eq_getElem?_getD, (t p).2]
              rw [hlist, QBF.eval_iff] at hfalse
              have hiff : ((fbRelAtom v₀ zeroVal q idx (List.ofFn fun p => (lift (h (t p))).1)).eval
                  σ = true) ↔ SRel f idx t = true := by
                change ((fbRelAtom v₀ zeroVal q idx
                  (List.ofFn fun p => (lift ((h ∘ t) p)).1)).eval σ = true) ↔ SRel f idx t = true
                rw [← hTrel idx (h ∘ t), hSRel f idx t]
                exact h.map_rel' (v₀.symbol idx).2 t
              cases hb1 : (fbRelAtom v₀ zeroVal q idx (List.ofFn fun p => (lift (h (t p))).1)).eval
                  σ
              · rw [hb1] at hiff hfalse
                cases hb2 : SRel f idx t
                · rw [hb2] at hfalse; simp [QBF.eval_bot] at hfalse
                · rw [hb2] at hiff; exact Bool.noConfusion (hiff.mpr rfl)
              · rw [hb1] at hiff hfalse
                cases hb2 : SRel f idx t
                · rw [hb2] at hiff; exact Bool.noConfusion (hiff.mp rfl)
                · rw [hb2] at hfalse; simp [QBF.eval_top] at hfalse
          · push Not at hhit
            have hhitLt : ∀ u : Fin (nf f), (h u).1 < d := fun u => by
              have hlt := (h u).2
              have hne : (h u).1 ≠ d := by
                have := Fin.val_ne_of_ne (hhit u)
                simpa [Fin.val_last] using this
              omega
            let _ := Sf f
            let embM : Fin (nf f) ↪[L₀] M :=
              { toFun := fun u => a (eRep ⟨(h u).1, hhitLt u⟩).1
                inj' := fun u₁ u₂ he => h.injective (Fin.ext (by
                  have := congrArg Fin.val (hrepInj he); simpa using this))
                map_fun' := fun fn => IsEmpty.elim inferInstance fn
                map_rel' := fun {n} r t => by
                  let idx : Fin v₀.count := ⟨v₀.index ⟨n, r⟩, v₀.index_lt ⟨n, r⟩⟩
                  have hsym : v₀.symbol idx = ⟨n, r⟩ := v₀.symbol.apply_symm_apply ⟨n, r⟩
                  have hcast : ∀ (s : Σ k, L₀.Relations k) (hidx : v₀.symbol idx = s)
                      (t0 : Fin s.1 → Fin (nf f)),
                      (@Structure.RelMap L₀ _ T _ s.2 (h ∘ t0) ↔
                        @Structure.RelMap L₀ _ (Sf f) _ s.2 t0) →
                      (Structure.RelMap s.2 (fun p => a (eRep ⟨(h (t0 p)).1, hhitLt (t0 p)⟩).1) ↔
                        @Structure.RelMap L₀ _ (Sf f) _ s.2 t0) := by
                    intro s hidx
                    cases hidx
                    intro t0 hrel'
                    rw [← hrel']
                    have htr := hTrel idx (h ∘ t0)
                    have htf : (List.ofFn fun p => (lift (h (t0 p))).1) =
                        List.ofFn fun p => (eRep ⟨(h (t0 p)).1, hhitLt (t0 p)⟩).1.1 := by
                      congr 1; funext p
                      have hcast' : h (t0 p) = Fin.castSucc ⟨(h (t0 p)).1, hhitLt (t0 p)⟩ :=
                        Fin.ext rfl
                      conv_lhs => rw [hcast']
                      simp only [lift, Fin.snoc_castSucc, Fin.val_castSucc]
                    have hm := hmatch.2 idx (fun p => (eRep ⟨(h (t0 p)).1, hhitLt (t0 p)⟩).1)
                    dsimp only [Function.comp_def] at htr hm ⊢
                    rw [htr, htf]
                    exact hm.symm
                  exact hcast ⟨n, r⟩ hsym t (h.map_rel' r t) }
            exact ((hfb (nf f) (Sf f)).mp ⟨embM⟩ f).elim (Embedding.refl L₀ (Fin (nf f)))
      -- Extend `Fin d ↪[L₀] M` to `Fin (d + 1) ↪[L₀] M` using `hhom.extend_embedding`
      let Td : L₀.Structure (Fin d) :=
        { funMap := fun fn => IsEmpty.elim inferInstance fn
          RelMap := fun r t => @Structure.RelMap L₀ _ T _ r (Fin.castSucc ∘ t) }
      let _ := Td
      let gCast : @Embedding L₀ (Fin d) (Fin (d + 1)) Td T :=
        { toFun := Fin.castSucc
          inj' := Fin.castSucc_injective d
          map_fun' := fun fn => IsEmpty.elim inferInstance fn
          map_rel' := fun _ _ => Iff.rfl }
      let fOld : @Embedding L₀ (Fin d) M Td _ :=
        { toFun := fun u => a (eRep u).1
          inj' := hrepInj
          map_fun' := fun fn => IsEmpty.elim inferInstance fn
          map_rel' := fun {n} r t => by
            let idx : Fin v₀.count := ⟨v₀.index ⟨n, r⟩, v₀.index_lt ⟨n, r⟩⟩
            have hsym : v₀.symbol idx = ⟨n, r⟩ := v₀.symbol.apply_symm_apply ⟨n, r⟩
            have hcast : ∀ (s : Σ k, L₀.Relations k) (hidx : v₀.symbol idx = s)
                (t0 : Fin s.1 → Fin d),
                Structure.RelMap s.2 (fun p => a (eRep (t0 p)).1) ↔
                  @Structure.RelMap L₀ _ Td _ s.2 t0 := by
              intro s hidx
              cases hidx
              intro t0
              have htr := hTrel idx (Fin.castSucc ∘ t0)
              have hm := hmatch.2 idx (fun p => (eRep (t0 p)).1)
              change Structure.RelMap (v₀.symbol idx).2 (a ∘ fun p => (eRep (t0 p)).1) ↔
                @Structure.RelMap L₀ _ T _ (v₀.symbol idx).2 (Fin.castSucc ∘ t0)
              rw [← hm, htr]
              have hlf : (fun p => (lift ((Fin.castSucc ∘ t0) p)).1) =
                  fun p => (eRep (t0 p)).1.1 := by funext p; simp [lift]
              rw [hlf]
            exact hcast ⟨n, r⟩ hsym t }
      have hFGd : @Structure.FG L₀ (Fin d) Td :=
        ⟨⟨Finset.univ, by
          ext u; simp only [Substructure.mem_top, iff_true]
          exact Substructure.subset_closure (by simp)⟩⟩
      obtain ⟨f', hf'⟩ := @IsUltrahomogeneous.extend_embedding L₀ M _ hhom (Fin d) Td hFGd
        (Fin (d + 1)) T hTembed fOld gCast
      set x : M := f' (Fin.last d)
      have hf'_old : ∀ u : Fin d, f' u.castSucc = a (eRep u).1 := fun u => by
        have := congrFun (congrArg DFunLike.coe hf') u
        exact this.symm
      have hx_fresh : ∀ j : Fin i, x ≠ a j := by
        intro j hxj
        let u := minRepOf j
        have h1 : f' (Fin.last d) = f' u.castSucc := by rw [hf'_old u, hminRep_eq j]; exact hxj
        exact (Fin.castSucc_lt_last u).ne' (f'.injective h1)
      -- Strong induction on `xs.sum` reducing non-representative entries `< i` via `hCongOld`
      have hCongReduce : ∀ (idx : Fin v₀.count), (v₀.symbol idx).1 ≠ 0 →
          ∀ (s : ℕ) (xs : List ℕ), xs.sum ≤ s → xs ∈ tuplesWithMax i (v₀.symbol idx).1 →
            (fbRelAtom v₀ zeroVal q idx xs).eval σ =
              (fbRelAtom v₀ zeroVal q idx (xs.map fun y =>
                if hy : y < i then (eRep (minRepOf ⟨y, hy⟩)).1.1 else i)).eval σ := by
        intro idx h0 s
        induction s with
        | zero =>
          intro xs hsum hmem
          obtain ⟨hl, hle, _⟩ := mem_tuplesWithMax.mp hmem
          have hmap : xs.map (fun y => if hy : y < i then (eRep (minRepOf ⟨y, hy⟩)).1.1 else i) =
              xs := by
            conv_rhs => rw [← List.map_id xs]
            apply List.map_congr_left
            intro y hy
            have hy0 : y = 0 := Nat.eq_zero_of_le_zero ((List.le_sum_of_mem hy).trans hsum)
            subst hy0
            by_cases hi0 : 0 < i
            · rw [dite_eq_left hi0]
              have := hminRep_le ⟨0, hi0⟩
              exact Nat.eq_zero_of_le_zero this
            · rw [dite_eq_right hi0]; simp only [id_eq]; omega
          rw [hmap]
        | succ s ih =>
          intro xs hsum hmem
          obtain ⟨hl, hle, hi_in⟩ := mem_tuplesWithMax.mp hmem
          by_cases hall : ∀ y ∈ xs, ∀ hy : y < i, (eRep (minRepOf ⟨y, hy⟩)).1.1 = y
          · have hmap : xs.map (fun y => if hy : y < i then (eRep (minRepOf ⟨y, hy⟩)).1.1 else i) =
                xs := by
              conv_rhs => rw [← List.map_id xs]
              apply List.map_congr_left
              intro y hy
              by_cases hyi : y < i
              · rw [dite_eq_left hyi]; exact hall y hy hyi
              · rw [dite_eq_right hyi]; simp only [id_eq]; have := hle y hy; omega
            rw [hmap]
          · push Not at hall
            obtain ⟨y, hy_in, hy_lt, hy_ne⟩ := hall
            set r := (eRep (minRepOf ⟨y, hy_lt⟩)).1.1
            have hr_le : r ≤ y := hminRep_le ⟨y, hy_lt⟩
            have hr_lt : r < y := Nat.lt_of_le_of_ne hr_le hy_ne
            let xs' := xs.map fun z => if z = y then r else z
            have hxs'_mem : xs' ∈ tuplesWithMax i (v₀.symbol idx).1 := by
              rw [mem_tuplesWithMax]
              refine ⟨by simp [xs', hl], fun z hz => ?_, ?_⟩
              · rw [List.mem_map] at hz; obtain ⟨u, hu, rfl⟩ := hz
                have := hle u hu; split_ifs <;> omega
              · rw [List.mem_map]; exact ⟨i, hi_in, by simp [show i ≠ y by omega]⟩
            have hxs'_sum : xs'.sum < xs.sum := by
              have haux : ∀ l : List ℕ, (∀ z ∈ l, (if z = y then r else z) ≤ z) →
                  (y ∈ l → (l.map fun z => if z = y then r else z).sum < l.sum) ∧
                  (l.map fun z => if z = y then r else z).sum ≤ l.sum := by
                intro l
                induction l with
                | nil => intro _; exact ⟨fun h => by simp at h, le_rfl⟩
                | cons a l ihl =>
                  intro hle'
                  have ⟨h1, h2⟩ := ihl fun z hz => hle' z (List.mem_cons_of_mem _ hz)
                  have ha := hle' a List.mem_cons_self
                  simp only [List.map_cons, List.sum_cons, List.mem_cons]
                  refine ⟨?_, by omega⟩
                  rintro (rfl | hl')
                  · simp only [↓reduceIte]; omega
                  · have := h1 hl'; omega
              exact (haux xs (fun z _ => by split_ifs <;> omega)).1 hy_in
            have heq_ry : σ (fbEqVar q r y) = true := by
              have hmy := hmatch.1 (eRep (minRepOf ⟨y, hy_lt⟩)).1 ⟨y, hy_lt⟩
              have hr_def : (eRep (minRepOf ⟨y, hy_lt⟩)).1.1 = r := rfl
              rw [hr_def] at hmy
              have hne_ry : r ≠ y := Nat.ne_of_lt hr_lt
              simp only [fbEqAtom, hne_ry, hr_lt, ↓reduceIte, QBF.eval_var] at hmy
              exact hmy.mpr (hminRep_eq ⟨y, hy_lt⟩)
            simp only [fbValidCongOld, QBF.eval_conj, List.all_eq_true, List.mem_flatMap,
              List.mem_range, List.mem_finRange, true_and] at hCongOld
            have hco := hCongOld _ ⟨y, hy_lt, r, hr_lt, idx, by
              simp only [h0, ↓reduceIte, List.mem_map]
              exact ⟨xs, hmem, rfl⟩⟩
            simp only [QBF.eval_imp, QBF.eval_iff, QBF.eval_var, Bool.or_eq_true,
              Bool.not_eq_true', beq_iff_eq] at hco
            have hstep : (fbRelAtom v₀ zeroVal q idx xs).eval σ =
                (fbRelAtom v₀ zeroVal q idx xs').eval σ := by
              rcases hco with hbad | hok
              · rw [heq_ry] at hbad; exact Bool.noConfusion hbad
              · exact hok
            have hmap_eq :
                xs'.map (fun z => if hz : z < i then (eRep (minRepOf ⟨z, hz⟩)).1.1 else i) =
                xs.map (fun z => if hz : z < i then (eRep (minRepOf ⟨z, hz⟩)).1.1 else i) := by
              rw [List.map_map]
              apply List.map_congr_left
              intro z _
              dsimp only [Function.comp_def]
              by_cases hzy : z = y
              · rw [hzy]
                simp only [↓reduceIte, show r < i by omega, hy_lt, ↓reduceDIte]
                have hrr : minRepOf ⟨r, by omega⟩ = minRepOf ⟨y, hy_lt⟩ := by
                  apply hrepInj
                  dsimp only
                  rw [hminRep_eq ⟨r, by omega⟩, hminRep_eq ⟨y, hy_lt⟩]
                rw [hrr]
              · simp [hzy]
            rw [hstep, ih xs' (by omega) hxs'_mem, hmap_eq]
      refine ⟨x, ?_, ?_⟩
      · intro u w
        refine Fin.lastCases ?_ (fun u' => ?_) u
        · refine Fin.lastCases ?_ (fun w' => ?_) w
          · simp [fbEqAtom, Fin.snoc_last]
          · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
            have hne : i ≠ w'.1 := Nat.ne_of_gt w'.2
            have hnotlt : ¬ i < w'.1 := Nat.not_lt_of_gt w'.2
            simp only [fbEqAtom, hne, hnotlt, ↓reduceIte, QBF.eval_var, hneAll w']
            exact ⟨fun h => Bool.noConfusion h, fun h => absurd h (hx_fresh w')⟩
        · refine Fin.lastCases ?_ (fun w' => ?_) w
          · simp only [Fin.snoc_last, Fin.snoc_castSucc, Fin.val_last, Fin.val_castSucc]
            have hne : u'.1 ≠ i := Nat.ne_of_lt u'.2
            simp only [fbEqAtom, hne, u'.2, ↓reduceIte, QBF.eval_var, hneAll u']
            exact ⟨fun h => Bool.noConfusion h, fun h => absurd h.symm (hx_fresh u')⟩
          · simpa [Fin.snoc_castSucc] using hmatch.1 u' w'
      · intro idx t
        by_cases h0 : (v₀.symbol idx).1 = 0
        · exact hzeroAt idx t x h0
        · by_cases hhit : ∃ p, (t p).1 = i
          · obtain ⟨p₀, hp₀⟩ := hhit
            let xs := List.ofFn fun p => (t p).1
            have hmem : xs ∈ tuplesWithMax i (v₀.symbol idx).1 := by
              rw [mem_tuplesWithMax]
              refine ⟨by simp [xs], fun z hz => ?_, ?_⟩
              · rw [List.mem_ofFn] at hz; obtain ⟨p, rfl⟩ := hz; have := (t p).2; omega
              · rw [List.mem_ofFn]; exact ⟨p₀, hp₀⟩
            rw [hCongReduce idx h0 xs.sum xs le_rfl hmem]
            let tD : Fin (v₀.symbol idx).1 → Fin (d + 1) := fun p =>
              if hp : (t p).1 < i then (minRepOf ⟨(t p).1, hp⟩).castSucc else Fin.last d
            have hlist : xs.map (fun y => if hy : y < i then (eRep (minRepOf ⟨y, hy⟩)).1.1 else i) =
                List.ofFn fun p => (lift (tD p)).1 := by
              rw [List.map_ofFn]; congr 1; funext p
              dsimp only [Function.comp_def, tD, lift]
              split_ifs <;> simp
            rw [hlist, ← hTrel idx tD]
            have hft : f' ∘ tD = Fin.snoc a x ∘ t := by
              funext p
              dsimp only [Function.comp_def, tD]
              split_ifs with hp
              · rw [hf'_old, hminRep_eq ⟨(t p).1, hp⟩]
                have htp : t p = Fin.castSucc ⟨(t p).1, hp⟩ := Fin.ext rfl
                conv_rhs => rw [htp]
                simp only [Fin.snoc_castSucc]
              · have htp : t p = Fin.last i :=
                  Fin.ext (by simp only [Fin.val_last]; have := (t p).2; omega)
                conv_rhs => rw [htp]
                simp only [Fin.snoc_last]; rfl
            rw [← hft]
            exact (f'.map_rel' (v₀.symbol idx).2 tD).symm
          · let t' : Fin (v₀.symbol idx).1 → Fin i := fun p =>
              ⟨(t p).1, by have := (t p).2; have : (t p).1 ≠ i := fun h => hhit ⟨p, h⟩; omega⟩
            have hfun : Fin.snoc a x ∘ t = a ∘ t' := by
              funext p
              dsimp only [Function.comp_def]
              have htp : t p = Fin.castSucc (t' p) := Fin.ext rfl
              conv_lhs => rw [htp]
              simp only [Fin.snoc_castSucc]
            rw [hfun]
            exact hmatch.2 idx t'
  · rintro ⟨x, hmatch'⟩
    simp only [fbValidExt, QBF.eval_and, Bool.and_eq_true]
    refine ⟨?_, ⟨?_, ?_⟩, ?_⟩
    · -- `fbValidEq`
      simp only [fbValidEq, QBF.eval_conj, List.all_eq_true, List.mem_flatMap, List.mem_range]
      rintro φ ⟨j₁, hj₁, j₂, hj₂, hmem⟩
      have h12 := hmatch'.1 ⟨j₂, by omega⟩ ⟨j₁, by omega⟩
      have h2i := hmatch'.1 ⟨j₂, by omega⟩ (Fin.last i)
      have h1i := hmatch'.1 ⟨j₁, by omega⟩ (Fin.last i)
      simp only [fbEqAtom, Fin.val_last, show j₂ ≠ j₁ by omega, hj₂, show j₂ ≠ i by omega,
        show j₂ < i by omega, show j₁ ≠ i by omega, hj₁, ↓reduceIte, QBF.eval_var] at h12 h2i h1i
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · simp only [QBF.eval_imp, QBF.eval_iff, QBF.eval_var, Bool.or_eq_true, Bool.not_eq_true',
          beq_iff_eq]
        by_cases h : σ (fbEqVar q j₂ j₁) = true
        · right
          have heq := h12.mp h
          cases h2 : σ (fbEqVar q j₂ i) <;> cases h1 : σ (fbEqVar q j₁ i) <;> simp_all
        · left; exact Bool.eq_false_iff.mpr h
      · simp only [QBF.eval_imp, QBF.eval_and, QBF.eval_var, Bool.or_eq_true, Bool.not_eq_true',
          Bool.and_eq_false_iff]
        by_cases h : σ (fbEqVar q j₂ i) = true ∧ σ (fbEqVar q j₁ i) = true
        · right; exact h12.mpr ((h2i.mp h.1).trans (h1i.mp h.2).symm)
        · left
          by_cases h2 : σ (fbEqVar q j₂ i) = true
          · right; exact Bool.eq_false_iff.mpr (fun h1 => h ⟨h2, h1⟩)
          · left; exact Bool.eq_false_iff.mpr h2
    · -- `fbValidCongNew`
      simp only [fbValidCongNew, QBF.eval_conj, List.all_eq_true, List.mem_flatMap, List.mem_range,
        List.mem_finRange, true_and]
      rintro φ ⟨j, hj, idx, hmem⟩
      split_ifs at hmem with h0
      · simp at hmem
      · rw [List.mem_map] at hmem; obtain ⟨xs, hxs, rfl⟩ := hmem
        obtain ⟨hl, hle, _⟩ := mem_tuplesWithMax.mp hxs
        simp only [QBF.eval_imp, QBF.eval_iff, QBF.eval_var, Bool.or_eq_true, Bool.not_eq_true',
          beq_iff_eq]
        by_cases hji : σ (fbEqVar q j i) = true
        · right
          have haeq : (Fin.snoc a x : Fin (i + 1) → M) ⟨j, by omega⟩ =
              (Fin.snoc a x : Fin (i + 1) → M) (Fin.last i) := by
            have := hmatch'.1 ⟨j, by omega⟩ (Fin.last i)
            simp only [fbEqAtom, Fin.val_last, show j ≠ i by omega, hj, ↓reduceIte,
              QBF.eval_var] at this
            exact this.mp hji
          let t₁ : Fin (v₀.symbol idx).1 → Fin (i + 1) := fun p =>
            ⟨xs[p.1]'(by omega), Nat.lt_succ_of_le (hle _ (List.getElem_mem _))⟩
          let t₂ : Fin (v₀.symbol idx).1 → Fin (i + 1) := fun p =>
            if (t₁ p).1 = i then ⟨j, by omega⟩ else t₁ p
          have ht1 : (List.ofFn fun p => (t₁ p).1) = xs := by
            apply List.ext_getElem (by simp [hl]); intro p hp1 _; simp [t₁]
          have ht2 : (List.ofFn fun p => (t₂ p).1) = xs.map (fun u => if u = i then j else u) := by
            apply List.ext_getElem (by simp [hl]); intro p hp1 _; simp [t₂, t₁]; split_ifs <;> rfl
          have hfun : Fin.snoc a x ∘ t₁ = Fin.snoc a x ∘ t₂ := by
            funext p; dsimp only [Function.comp_def, t₂]; split_ifs with hpi
            · rw [show t₁ p = Fin.last i from Fin.ext hpi, haeq]
            · rfl
          have h1 := hmatch'.2 idx t₁
          have h2 := hmatch'.2 idx t₂
          rw [ht1] at h1; rw [ht2] at h2; rw [hfun] at h1
          cases hb1 : (fbRelAtom v₀ zeroVal q idx xs).eval σ <;>
            cases hb2 : (fbRelAtom v₀ zeroVal q idx (xs.map fun u => if u = i then j else u)).eval σ
            <;> simp_all
        · left; exact Bool.eq_false_iff.mpr hji
    · -- `fbValidCongOld`
      simp only [fbValidCongOld, QBF.eval_conj, List.all_eq_true, List.mem_flatMap, List.mem_range,
        List.mem_finRange, true_and]
      rintro φ ⟨j₁, hj₁, j₂, hj₂, idx, hmem⟩
      split_ifs at hmem with h0
      · simp at hmem
      · rw [List.mem_map] at hmem; obtain ⟨xs, hxs, rfl⟩ := hmem
        obtain ⟨hl, hle, _⟩ := mem_tuplesWithMax.mp hxs
        simp only [QBF.eval_imp, QBF.eval_iff, QBF.eval_var, Bool.or_eq_true, Bool.not_eq_true',
          beq_iff_eq]
        by_cases h12 : σ (fbEqVar q j₂ j₁) = true
        · right
          have haeq : (Fin.snoc a x : Fin (i + 1) → M) ⟨j₂, by omega⟩ =
              (Fin.snoc a x : Fin (i + 1) → M) ⟨j₁, by omega⟩ := by
            have := hmatch'.1 ⟨j₂, by omega⟩ ⟨j₁, by omega⟩
            simp only [fbEqAtom, show j₂ ≠ j₁ by omega, hj₂, ↓reduceIte, QBF.eval_var] at this
            exact this.mp h12
          let t₁ : Fin (v₀.symbol idx).1 → Fin (i + 1) := fun p =>
            ⟨xs[p.1]'(by omega), Nat.lt_succ_of_le (hle _ (List.getElem_mem _))⟩
          let t₂ : Fin (v₀.symbol idx).1 → Fin (i + 1) := fun p =>
            if (t₁ p).1 = j₁ then ⟨j₂, by omega⟩ else t₁ p
          have ht1 : (List.ofFn fun p => (t₁ p).1) = xs := by
            apply List.ext_getElem (by simp [hl]); intro p hp1 _; simp [t₁]
          have ht2 : (List.ofFn fun p => (t₂ p).1) =
              xs.map (fun u => if u = j₁ then j₂ else u) := by
            apply List.ext_getElem (by simp [hl]); intro p hp1 _; simp [t₂, t₁]; split_ifs <;> rfl
          have hfun : Fin.snoc a x ∘ t₁ = Fin.snoc a x ∘ t₂ := by
            funext p; dsimp only [Function.comp_def, t₂]; split_ifs with hpi
            · rw [show t₁ p = ⟨j₁, by omega⟩ from Fin.ext hpi, haeq]
            · rfl
          have h1 := hmatch'.2 idx t₁
          have h2 := hmatch'.2 idx t₂
          rw [ht1] at h1; rw [ht2] at h2; rw [hfun] at h1
          cases hb1 : (fbRelAtom v₀ zeroVal q idx xs).eval σ <;>
            cases hb2 : (fbRelAtom v₀ zeroVal q idx (xs.map fun u => if u = j₁ then j₂ else u)).eval
              σ <;> simp_all
        · left; exact Bool.eq_false_iff.mpr h12
    · -- `fbValidForb`
      simp only [fbValidForb, QBF.eval_conj, List.all_eq_true, List.mem_flatMap, List.mem_finRange,
        true_and]
      rintro φ ⟨f, hmem⟩
      split_ifs at hmem with h0
      · simp at hmem
      · rw [List.mem_map] at hmem; obtain ⟨g, hg, rfl⟩ := hmem
        obtain ⟨hl, hle, _⟩ := mem_tuplesWithMax.mp hg
        simp only [fbForbGuard, QBF.eval_not, QBF.eval_and, Bool.not_eq_true',
          Bool.and_eq_false_iff, QBF.eval_conj, List.all_eq_false]
        by_contra hboth
        push Not at hboth
        let ax : Fin (i + 1) → M := Fin.snoc a x
        have hpairs : ∀ u w : Fin (nf f), u.1 < w.1 →
            ax ⟨g[u.1]'(by omega), Nat.lt_succ_of_le (hle _ (List.getElem_mem _))⟩ ≠
            ax ⟨g[w.1]'(by omega), Nat.lt_succ_of_le (hle _ (List.getElem_mem _))⟩ := by
          intro u w huw
          have h1 := hboth.1 _ (List.mem_flatMap.mpr
            ⟨w.1, List.mem_range.mpr w.2, List.mem_map.mpr ⟨u.1, List.mem_range.mpr huw, rfl⟩⟩)
          simp only [QBF.eval_not, Bool.not_eq_true'] at h1
          have hgu : g.getD u.1 0 = g[u.1]'(by omega) := by
            simp [List.getD_eq_getElem?_getD, show u.1 < g.length by omega]
          have hgw : g.getD w.1 0 = g[w.1]'(by omega) := by
            simp [List.getD_eq_getElem?_getD, show w.1 < g.length by omega]
          rw [hgu, hgw] at h1
          intro heq
          have := (hmatch'.1 ⟨g[u.1]'(by omega), Nat.lt_succ_of_le (hle _ (List.getElem_mem _))⟩
            ⟨g[w.1]'(by omega), Nat.lt_succ_of_le (hle _ (List.getElem_mem _))⟩).mpr heq
          rw [this] at h1; exact Bool.noConfusion h1
        let _ := Sf f
        let emb : Fin (nf f) ↪[L₀] M :=
          { toFun := fun u =>
              ax ⟨g[u.1]'(by omega), Nat.lt_succ_of_le (hle _ (List.getElem_mem _))⟩
            inj' := fun u w heq => by
              rcases lt_trichotomy u.1 w.1 with hlt | he | hgt
              · exact absurd heq (hpairs u w hlt)
              · exact Fin.ext he
              · exact absurd heq.symm (hpairs w u hgt)
            map_fun' := fun fn => IsEmpty.elim inferInstance fn
            map_rel' := fun {n} r t => by
              let idx : Fin v₀.count := ⟨v₀.index ⟨n, r⟩, v₀.index_lt ⟨n, r⟩⟩
              have hsym : v₀.symbol idx = ⟨n, r⟩ := v₀.symbol.apply_symm_apply ⟨n, r⟩
              have hcast : ∀ (s : Σ k, L₀.Relations k) (hidx : v₀.symbol idx = s)
                  (t0 : Fin s.1 → Fin (nf f)),
                  Structure.RelMap s.2 (fun p =>
                    ax ⟨g[(t0 p).1]'(by omega), Nat.lt_succ_of_le (hle _ (List.getElem_mem _))⟩) ↔
                  @Structure.RelMap L₀ _ (Sf f) _ s.2 t0 := by
                intro s hidx
                cases hidx
                intro t0
                have h2 := hboth.2 _ (List.mem_flatMap.mpr
                  ⟨idx, List.mem_finRange idx, List.mem_map.mpr
                    ⟨t0, Finset.mem_toList.mpr (Finset.mem_univ _), rfl⟩⟩)
                have hm := hmatch'.2 idx (fun p =>
                  ⟨g[(t0 p).1]'(by omega), Nat.lt_succ_of_le (hle _ (List.getElem_mem _))⟩)
                have hsrel := hSRel f idx t0
                rw [QBF.eval_iff, beq_iff_eq] at h2
                have hgd : (List.ofFn fun p => g.getD (t0 p).1 0) =
                    List.ofFn fun p => g[(t0 p).1]'(by omega) := by
                  congr 1; funext p
                  simp [List.getD_eq_getElem?_getD, show (t0 p).1 < g.length by omega]
                rw [hgd] at h2
                have heqv : ((fbRelAtom v₀ zeroVal q idx
                    (List.ofFn fun p => g[(t0 p).1]'(by omega))).eval σ = true) ↔
                    SRel f idx t0 = true := by
                  cases hb : SRel f idx t0
                  · simp only [hb, Bool.false_eq_true, ↓reduceIte, QBF.eval_bot] at h2
                    simp only [h2, Bool.false_eq_true]
                  · simp only [hb, ↓reduceIte, QBF.eval_top] at h2
                    simp only [h2]
                rw [hm, hsrel] at heqv
                exact heqv
              exact hcast ⟨n, r⟩ hsym t }
        exact ((hfb (nf f) (Sf f)).mp ⟨emb⟩ f).elim (Embedding.refl L₀ (Fin (nf f)))


/-! ### Polynomial-time computability of validity guards -/

private theorem polyTime_pair_fst_bin :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encNat :=
  ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst encUnary encUnary)

private theorem polyTime_pair_snd_bin :
    ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encNat :=
  ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encUnary encUnary)

/-- `fbEqAtom` is computable in polynomial time. -/
theorem computableInPolyTime_fbEqAtom :
    ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => fbEqAtom p.1 p.2.1 p.2.2)
      (encPair encNat (encPair encNat encNat)) encQBF := by
  set encIn := encPair encNat (encPair encNat encNat)
  have hq : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.1) encIn encNat :=
    ComputableInPolyTime.fst _ _
  have hu : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.1) encIn encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hw : ComputableInPolyTime (fun p : ℕ × ℕ × ℕ => p.2.2) encIn encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have heq := ComputableInPolyTime.decide_eq' hu hw
  have hlt := ComputableInPolyTime.binary_lt' hu hw
  have hv1 := TQBF.computableInPolyTime_var computableInPolyTime_fbEqVar
  have hv2 := TQBF.computableInPolyTime_var
    (computableInPolyTime_fbEqVar.comp (hq.prod (hw.prod hu)))
  exact polyTime_congr_pspace (heq.ite (ComputableInPolyTime.const QBF.top) (hlt.ite hv1 hv2))
    fun p => by simp [fbEqAtom]

/-- `fbRelAtom` is computable in polynomial time. -/
theorem computableInPolyTime_fbRelAtom {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool) (idx : Fin v₀.count) :
    ComputableInPolyTime (fun p : ℕ × List ℕ => fbRelAtom v₀ zeroVal p.1 idx p.2)
      (encPair encNat (encList encNat)) encQBF := by
  by_cases h0 : (v₀.symbol idx).1 = 0
  · exact polyTime_congr_pspace
      (ComputableInPolyTime.const (if zeroVal idx then QBF.top else QBF.bot))
      fun _ => by simp [fbRelAtom, h0]
  · exact polyTime_congr_pspace
      (TQBF.computableInPolyTime_var
        (computableInPolyTime_fbRelVar (maxArity v₀) idx.1 (v₀.symbol idx).1))
      fun _ => by simp [fbRelAtom, h0]

/-- `fbVarsAt` is computable in polynomial time. -/
theorem computableInPolyTime_fbVarsAt {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀) :
    ComputableInPolyTime (fun p : ℕ × ℕ => fbVarsAt v₀ p.1 p.2)
      (encPair encUnary encUnary) (encList encNat) := by
  unfold fbVarsAt
  have hqB := polyTime_pair_fst_bin
  have hiB := polyTime_pair_snd_bin
  have hiU := ComputableInPolyTime.snd encUnary encUnary
  have heqPart : ComputableInPolyTime
      (fun p : ℕ × ℕ => (List.range p.2).map fun j => fbEqVar p.1 j p.2)
      (encPair encUnary encUnary) (encList encNat) := by
    have hstep : ComputableInPolyTime (fun q : (ℕ × ℕ) × ℕ => fbEqVar q.1.1 q.2 q.1.2)
        (encPair (encPair encNat encNat) encNat) encNat :=
      computableInPolyTime_fbEqVar.comp
        (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
          ((ComputableInPolyTime.snd _ _).prod
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))))
    exact ComputableInPolyTime.mapWith hstep (hqB.prod hiB)
      (computableInPolyTime_rangeNat.comp hiU)
  have hrelPart : ComputableInPolyTime
      (fun p : ℕ × ℕ =>
        (List.finRange v₀.count).flatMap fun idx =>
          if (v₀.symbol idx).1 = 0 then []
          else (tuplesWithMax p.2 (v₀.symbol idx).1).map fun xs =>
            fbRelVar (maxArity v₀) p.1 idx.1 (v₀.symbol idx).1 xs)
      (encPair encUnary encUnary) (encList encNat) := by
    refine ComputableInPolyTime.flatMapConst (List.finRange v₀.count) fun idx _ => ?_
    split_ifs with h0
    · exact ComputableInPolyTime.const []
    · exact ComputableInPolyTime.mapWith
        (computableInPolyTime_fbRelVar (maxArity v₀) idx.1 (v₀.symbol idx).1)
        hqB ((computableInPolyTime_tuplesWithMax (v₀.symbol idx).1).comp hiU)
  exact (ComputableInPolyTime.listAppend encNat).comp (heqPart.prod hrelPart)

private theorem computableInPolyTime_fbValidEq :
    ComputableInPolyTime (fun p : ℕ × ℕ => fbValidEq p.1 p.2)
      (encPair encUnary encUnary) encQBF := by
  unfold fbValidEq
  apply TQBF.computableInPolyTime_conj
  have hqB := polyTime_pair_fst_bin
  have hiB := polyTime_pair_snd_bin
  have hiU := ComputableInPolyTime.snd encUnary encUnary
  have hinner : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × ℕ =>
        [QBF.imp (QBF.var (fbEqVar r.1.1.1 r.2 r.1.2))
            (QBF.iff (QBF.var (fbEqVar r.1.1.1 r.2 r.1.1.2))
              (QBF.var (fbEqVar r.1.1.1 r.1.2 r.1.1.2))),
         QBF.imp (QBF.and (QBF.var (fbEqVar r.1.1.1 r.2 r.1.1.2))
            (QBF.var (fbEqVar r.1.1.1 r.1.2 r.1.1.2)))
            (QBF.var (fbEqVar r.1.1.1 r.2 r.1.2))])
      (encPair (encPair (encPair encNat encNat) encNat) encNat) (encList encQBF) := by
    set encR := encPair (encPair (encPair encNat encNat) encNat) encNat
    have hq : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.1.1.1) encR encNat :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hi : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.1.1.2) encR encNat :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hj1 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.1.2) encR encNat :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hj2 : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.2) encR encNat :=
      ComputableInPolyTime.snd _ _
    have hv12 := TQBF.computableInPolyTime_var (computableInPolyTime_fbEqVar.comp
      (hq.prod (hj2.prod hj1)))
    have hv2i := TQBF.computableInPolyTime_var (computableInPolyTime_fbEqVar.comp
      (hq.prod (hj2.prod hi)))
    have hv1i := TQBF.computableInPolyTime_var (computableInPolyTime_fbEqVar.comp
      (hq.prod (hj1.prod hi)))
    have hf1 := TQBF.computableInPolyTime_imp hv12 (TQBF.computableInPolyTime_iff hv2i hv1i)
    have hf2 := TQBF.computableInPolyTime_imp (TQBF.computableInPolyTime_and hv2i hv1i) hv12
    exact (ComputableInPolyTime.cons encQBF).comp
      (hf1.prod ((ComputableInPolyTime.cons encQBF).comp
        (hf2.prod (ComputableInPolyTime.const []))))
  have houter : ComputableInPolyTime
      (fun r : (ℕ × ℕ) × ℕ =>
        (List.range r.2).flatMap fun j₂ =>
          [QBF.imp (QBF.var (fbEqVar r.1.1 j₂ r.2))
              (QBF.iff (QBF.var (fbEqVar r.1.1 j₂ r.1.2))
                (QBF.var (fbEqVar r.1.1 r.2 r.1.2))),
           QBF.imp (QBF.and (QBF.var (fbEqVar r.1.1 j₂ r.1.2))
              (QBF.var (fbEqVar r.1.1 r.2 r.1.2)))
              (QBF.var (fbEqVar r.1.1 j₂ r.2))])
      (encPair (encPair encNat encNat) encUnary) (encList encQBF) := by
    have hpar : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => (r.1, r.2))
        (encPair (encPair encNat encNat) encUnary) (encPair (encPair encNat encNat) encNat) :=
      (ComputableInPolyTime.fst _ _).prod
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.flatMapWith hinner hpar
      (computableInPolyTime_rangeNat.comp (ComputableInPolyTime.snd _ _))
  exact ComputableInPolyTime.flatMapWith houter (hqB.prod hiB)
    (ComputableInPolyTime.range.comp hiU)

private theorem computableInPolyTime_fbValidCongNew {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool) :
    ComputableInPolyTime (fun p : ℕ × ℕ => fbValidCongNew v₀ zeroVal p.1 p.2)
      (encPair encUnary encUnary) encQBF := by
  unfold fbValidCongNew
  apply TQBF.computableInPolyTime_conj
  have hqB := polyTime_pair_fst_bin
  have hiU := ComputableInPolyTime.snd encUnary encUnary
  have houter : ComputableInPolyTime
      (fun r : (ℕ × ℕ) × ℕ =>
        (List.finRange v₀.count).flatMap fun idx =>
          if (v₀.symbol idx).1 = 0 then []
          else (tuplesWithMax r.1.2 (v₀.symbol idx).1).map fun xs =>
            QBF.imp (QBF.var (fbEqVar r.1.1 r.2 r.1.2))
              (QBF.iff (fbRelAtom v₀ zeroVal r.1.1 idx xs)
                (fbRelAtom v₀ zeroVal r.1.1 idx (xs.map fun x => if x = r.1.2 then r.2 else x))))
      (encPair (encPair encNat encUnary) encNat) (encList encQBF) := by
    refine ComputableInPolyTime.flatMapConst (List.finRange v₀.count) fun idx _ => ?_
    split_ifs with h0
    · exact ComputableInPolyTime.const []
    · have hxsList : ComputableInPolyTime
          (fun r : (ℕ × ℕ) × ℕ => tuplesWithMax r.1.2 (v₀.symbol idx).1)
          (encPair (encPair encNat encUnary) encNat) (encList (encList encNat)) :=
        (computableInPolyTime_tuplesWithMax (v₀.symbol idx).1).comp
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      have hpar : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => (r.1.1, r.1.2, r.2))
          (encPair (encPair encNat encUnary) encNat) (encPair encNat (encPair encNat encNat)) :=
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
          ((ComputableInPolyTime.unary_to_binary.comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))).prod
            (ComputableInPolyTime.snd _ _))
      have hstep : ComputableInPolyTime
          (fun s : (ℕ × ℕ × ℕ) × List ℕ =>
            QBF.imp (QBF.var (fbEqVar s.1.1 s.1.2.2 s.1.2.1))
              (QBF.iff (fbRelAtom v₀ zeroVal s.1.1 idx s.2)
                (fbRelAtom v₀ zeroVal s.1.1 idx
                  (s.2.map fun x => if x = s.1.2.1 then s.1.2.2 else x))))
          (encPair (encPair encNat (encPair encNat encNat)) (encList encNat)) encQBF := by
        set encS := encPair (encPair encNat (encPair encNat encNat)) (encList encNat)
        have hq : ComputableInPolyTime (fun s : (ℕ × ℕ × ℕ) × List ℕ => s.1.1) encS encNat :=
          (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
        have hi : ComputableInPolyTime (fun s : (ℕ × ℕ × ℕ) × List ℕ => s.1.2.1) encS encNat :=
          (ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        have hj : ComputableInPolyTime (fun s : (ℕ × ℕ × ℕ) × List ℕ => s.1.2.2) encS encNat :=
          (ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        have hxs : ComputableInPolyTime (fun s : (ℕ × ℕ × ℕ) × List ℕ => s.2) encS
            (encList encNat) :=
          ComputableInPolyTime.snd _ _
        have hrepl : ComputableInPolyTime
            (fun s : (ℕ × ℕ × ℕ) × List ℕ => s.2.map fun x => if x = s.1.2.1 then s.1.2.2 else x)
            encS (encList encNat) := by
          have hr : ComputableInPolyTime (fun u : (ℕ × ℕ) × ℕ => if u.2 = u.1.1 then u.1.2 else u.2)
              (encPair (encPair encNat encNat) encNat) encNat :=
            polyTime_congr_pspace
              ((ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
                ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).ite
                ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
                (ComputableInPolyTime.snd _ _)) fun _ => by simp
          exact ComputableInPolyTime.mapWith hr (hi.prod hj) hxs
        have h1 := TQBF.computableInPolyTime_var (computableInPolyTime_fbEqVar.comp
          (hq.prod (hj.prod hi)))
        have h2 := (computableInPolyTime_fbRelAtom v₀ zeroVal idx).comp (hq.prod hxs)
        have h3 := (computableInPolyTime_fbRelAtom v₀ zeroVal idx).comp (hq.prod hrepl)
        exact TQBF.computableInPolyTime_imp h1 (TQBF.computableInPolyTime_iff h2 h3)
      exact ComputableInPolyTime.mapWith hstep hpar hxsList
  exact ComputableInPolyTime.flatMapWith houter (hqB.prod hiU)
    (computableInPolyTime_rangeNat.comp hiU)

private theorem computableInPolyTime_fbValidCongOld {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool) :
    ComputableInPolyTime (fun p : ℕ × ℕ => fbValidCongOld v₀ zeroVal p.1 p.2)
      (encPair encUnary encUnary) encQBF := by
  unfold fbValidCongOld
  apply TQBF.computableInPolyTime_conj
  have hqB := polyTime_pair_fst_bin
  have hiU := ComputableInPolyTime.snd encUnary encUnary
  have hinner : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × ℕ =>
        (List.finRange v₀.count).flatMap fun idx =>
          if (v₀.symbol idx).1 = 0 then []
          else (tuplesWithMax r.1.1.2 (v₀.symbol idx).1).map fun xs =>
            QBF.imp (QBF.var (fbEqVar r.1.1.1 r.2 r.1.2))
              (QBF.iff (fbRelAtom v₀ zeroVal r.1.1.1 idx xs)
                (fbRelAtom v₀ zeroVal r.1.1.1 idx
                  (xs.map fun x => if x = r.1.2 then r.2 else x))))
      (encPair (encPair (encPair encNat encUnary) encNat) encNat) (encList encQBF) := by
    refine ComputableInPolyTime.flatMapConst (List.finRange v₀.count) fun idx _ => ?_
    split_ifs with h0
    · exact ComputableInPolyTime.const []
    · have hxsList : ComputableInPolyTime
          (fun r : ((ℕ × ℕ) × ℕ) × ℕ => tuplesWithMax r.1.1.2 (v₀.symbol idx).1)
          (encPair (encPair (encPair encNat encUnary) encNat) encNat) (encList (encList encNat)) :=
        (computableInPolyTime_tuplesWithMax (v₀.symbol idx).1).comp
          ((ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
      have hpar : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ => (r.1.1.1, r.1.2, r.2))
          (encPair (encPair (encPair encNat encUnary) encNat) encNat)
          (encPair encNat (encPair encNat encNat)) :=
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).prod
          (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
            (ComputableInPolyTime.snd _ _))
      have hstep : ComputableInPolyTime
          (fun s : (ℕ × ℕ × ℕ) × List ℕ =>
            QBF.imp (QBF.var (fbEqVar s.1.1 s.1.2.2 s.1.2.1))
              (QBF.iff (fbRelAtom v₀ zeroVal s.1.1 idx s.2)
                (fbRelAtom v₀ zeroVal s.1.1 idx
                  (s.2.map fun x => if x = s.1.2.1 then s.1.2.2 else x))))
          (encPair (encPair encNat (encPair encNat encNat)) (encList encNat)) encQBF := by
        set encS := encPair (encPair encNat (encPair encNat encNat)) (encList encNat)
        have hq : ComputableInPolyTime (fun s : (ℕ × ℕ × ℕ) × List ℕ => s.1.1) encS encNat :=
          (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
        have hj1 : ComputableInPolyTime (fun s : (ℕ × ℕ × ℕ) × List ℕ => s.1.2.1) encS encNat :=
          (ComputableInPolyTime.fst _ _).comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        have hj2 : ComputableInPolyTime (fun s : (ℕ × ℕ × ℕ) × List ℕ => s.1.2.2) encS encNat :=
          (ComputableInPolyTime.snd _ _).comp
            ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        have hxs : ComputableInPolyTime (fun s : (ℕ × ℕ × ℕ) × List ℕ => s.2) encS
            (encList encNat) :=
          ComputableInPolyTime.snd _ _
        have hrepl : ComputableInPolyTime
            (fun s : (ℕ × ℕ × ℕ) × List ℕ => s.2.map fun x => if x = s.1.2.1 then s.1.2.2 else x)
            encS (encList encNat) := by
          have hr : ComputableInPolyTime (fun u : (ℕ × ℕ) × ℕ => if u.2 = u.1.1 then u.1.2 else u.2)
              (encPair (encPair encNat encNat) encNat) encNat :=
            polyTime_congr_pspace
              ((ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
                ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))).ite
                ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
                (ComputableInPolyTime.snd _ _)) fun _ => by simp
          exact ComputableInPolyTime.mapWith hr (hj1.prod hj2) hxs
        have h1 := TQBF.computableInPolyTime_var (computableInPolyTime_fbEqVar.comp
          (hq.prod (hj2.prod hj1)))
        have h2 := (computableInPolyTime_fbRelAtom v₀ zeroVal idx).comp (hq.prod hxs)
        have h3 := (computableInPolyTime_fbRelAtom v₀ zeroVal idx).comp (hq.prod hrepl)
        exact TQBF.computableInPolyTime_imp h1 (TQBF.computableInPolyTime_iff h2 h3)
      exact ComputableInPolyTime.mapWith hstep hpar hxsList
  have houter : ComputableInPolyTime
      (fun r : (ℕ × ℕ) × ℕ =>
        (List.range r.2).flatMap fun j₂ =>
          (List.finRange v₀.count).flatMap fun idx =>
            if (v₀.symbol idx).1 = 0 then []
            else (tuplesWithMax r.1.2 (v₀.symbol idx).1).map fun xs =>
              QBF.imp (QBF.var (fbEqVar r.1.1 j₂ r.2))
                (QBF.iff (fbRelAtom v₀ zeroVal r.1.1 idx xs)
                  (fbRelAtom v₀ zeroVal r.1.1 idx
                    (xs.map fun x => if x = r.2 then j₂ else x))))
      (encPair (encPair encNat encUnary) encUnary) (encList encQBF) := by
    have hpar : ComputableInPolyTime (fun r : (ℕ × ℕ) × ℕ => (r.1, r.2))
        (encPair (encPair encNat encUnary) encUnary) (encPair (encPair encNat encUnary) encNat) :=
      (ComputableInPolyTime.fst _ _).prod
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.flatMapWith hinner hpar
      (computableInPolyTime_rangeNat.comp (ComputableInPolyTime.snd _ _))
  exact ComputableInPolyTime.flatMapWith houter (hqB.prod hiU)
    (ComputableInPolyTime.range.comp hiU)

private theorem computableInPolyTime_fbForbGuard {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool)
    (n : ℕ) (SRel : ∀ idx : Fin v₀.count, (Fin (v₀.symbol idx).1 → Fin n) → Bool) :
    ComputableInPolyTime (fun p : ℕ × List ℕ => fbForbGuard v₀ zeroVal n SRel p.1 p.2)
      (encPair encNat (encList encNat)) encQBF := by
  unfold fbForbGuard
  set encIn := encPair encNat (encList encNat)
  have hq : ComputableInPolyTime (fun p : ℕ × List ℕ => p.1) encIn encNat :=
    ComputableInPolyTime.fst _ _
  have hg : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2) encIn (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hget (u : ℕ) : ComputableInPolyTime (fun p : ℕ × List ℕ => p.2.getD u 0) encIn encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) (encL := encList encNat) 0
      hg (ComputableInPolyTime.const u)
  have hpairs : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        (List.range n).flatMap fun w =>
          (List.range w).map fun u => QBF.not (fbEqAtom p.1 (p.2.getD u 0) (p.2.getD w 0)))
      encIn (encList encQBF) :=
    ComputableInPolyTime.flatMapConst (List.range n) fun w _ =>
      ComputableInPolyTime.mapConst (List.range w) fun u _ =>
        TQBF.computableInPolyTime_not (computableInPolyTime_fbEqAtom.comp
          (hq.prod ((hget u).prod (hget w))))
  have hrels : ComputableInPolyTime
      (fun p : ℕ × List ℕ =>
        (List.finRange v₀.count).flatMap fun idx =>
          ((Finset.univ : Finset (Fin (v₀.symbol idx).1 → Fin n)).toList).map fun t =>
            QBF.iff (fbRelAtom v₀ zeroVal p.1 idx (List.ofFn fun j => p.2.getD (t j).1 0))
              (if SRel idx t then QBF.top else QBF.bot))
      encIn (encList encQBF) :=
    ComputableInPolyTime.flatMapConst (List.finRange v₀.count) fun idx _ =>
      ComputableInPolyTime.mapConst _ fun t _ => by
        have hlist : ComputableInPolyTime
            (fun p : ℕ × List ℕ => List.ofFn fun j : Fin (v₀.symbol idx).1 => p.2.getD (t j).1 0)
            encIn (encList encNat) := by
          have haux : ComputableInPolyTime
              (fun p : ℕ × List ℕ =>
                (List.finRange (v₀.symbol idx).1).map fun j => p.2.getD (t j).1 0)
              encIn (encList encNat) :=
            ComputableInPolyTime.mapConst (List.finRange (v₀.symbol idx).1) fun j _ => hget (t j).1
          exact polyTime_congr_pspace haux fun p => by
            apply List.ext_getElem (by simp)
            intro i hi _; simp
        exact TQBF.computableInPolyTime_iff
          ((computableInPolyTime_fbRelAtom v₀ zeroVal idx).comp (hq.prod hlist))
          (ComputableInPolyTime.const _)
  exact TQBF.computableInPolyTime_not
    (TQBF.computableInPolyTime_and (TQBF.computableInPolyTime_conj hpairs)
      (TQBF.computableInPolyTime_conj hrels))

private theorem computableInPolyTime_fbValidForb {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool) (m : ℕ) (nf : Fin m → ℕ)
    (SRel : ∀ f : Fin m, ∀ idx : Fin v₀.count, (Fin (v₀.symbol idx).1 → Fin (nf f)) → Bool) :
    ComputableInPolyTime (fun p : ℕ × ℕ => fbValidForb v₀ zeroVal m nf SRel p.1 p.2)
      (encPair encUnary encUnary) encQBF := by
  unfold fbValidForb
  apply TQBF.computableInPolyTime_conj
  have hqB := polyTime_pair_fst_bin
  have hiU := ComputableInPolyTime.snd encUnary encUnary
  refine ComputableInPolyTime.flatMapConst (List.finRange m) fun f _ => ?_
  split_ifs with h0
  · exact ComputableInPolyTime.const []
  · exact ComputableInPolyTime.mapWith
      (computableInPolyTime_fbForbGuard v₀ zeroVal (nf f) (SRel f))
      hqB ((computableInPolyTime_tuplesWithMax (nf f)).comp hiU)

/-- `fbValidExt` is computable in polynomial time. -/
theorem computableInPolyTime_fbValidExt {L₀ : Language.{0, 0}} (v₀ : Vocabulary L₀)
    (zeroVal : Fin v₀.count → Bool) (m : ℕ) (nf : Fin m → ℕ)
    (SRel : ∀ f : Fin m, ∀ idx : Fin v₀.count, (Fin (v₀.symbol idx).1 → Fin (nf f)) → Bool) :
    ComputableInPolyTime (fun p : ℕ × ℕ => fbValidExt v₀ zeroVal m nf SRel p.1 p.2)
      (encPair encUnary encUnary) encQBF := by
  unfold fbValidExt
  exact TQBF.computableInPolyTime_and computableInPolyTime_fbValidEq
    (TQBF.computableInPolyTime_and
      (TQBF.computableInPolyTime_and (computableInPolyTime_fbValidCongNew v₀ zeroVal)
        (computableInPolyTime_fbValidCongOld v₀ zeroVal))
      (computableInPolyTime_fbValidForb v₀ zeroVal m nf SRel))


end FinitelyBoundedValid

end Papers.arxiv_2408_13840
