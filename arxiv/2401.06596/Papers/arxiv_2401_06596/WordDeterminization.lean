module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Löding, Wolfgang Thomas, "On the
   Boolean Closure of Deterministic Top-Down Tree Automata", arXiv:2401.06596,
   https://arxiv.org/abs/2401.06596, DOI: https://doi.org/10.1142/S0129054123480015. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_06596.SafraDeterminization
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Nondeterministic and Deterministic Parity Word Automata Determinization

Constructs a fully computable pipeline from nondeterministic parity word automata (`NPW`) to
deterministic parity word automata (`DPW`) and their complements, with state space `Fin M`:

1. `npwToNBA`: translates `NPW A n d` to an equivalent `NBA A (n + n * d)` by guessing the
   maximum even priority occurring infinitely often.
2. `nbaToDMA` (from `SafraDeterminization.lean`): Safra's determinization `NBA → DMA`.
3. `dmaToDPW`: translates `DMA A (Fin m)` (`0 < m`) to an equivalent `DPW` on
   `Equiv.Perm (Fin m) × Fin m` via the Latest Appearance Record (LAR) construction.
4. `DPW.complement`: complements a `DPW` by shifting all priorities by `+ 1`.
5. `npwToDPW` and `npwComplementToDPW`: end-to-end computable determinization and complementation
   producing a `DPW A (Fin M) D` via computable `permEquivFin`.

## Main definitions

- `NPW`, `NPW.IsRun`, `NPW.Accepts`: nondeterministic parity word automata.
- `DPW`, `DPW.run`, `DPW.Accepts`: deterministic parity word automata.
- `npwToNBA`, `dmaToDPW`, `DPW.complement`, `npwToDPW`, `npwComplementToDPW`.

## Main results

- `npwToNBA_accepts_iff`: correctness of `NPW → NBA`.
- `dmaToDPW_accepts_iff`: correctness of the LAR construction `DMA → DPW`.
- `DPW.complement_accepts_iff`: correctness of parity-shift complementation.
- `npwToDPW_accepts_iff`, `npwComplementToDPW_accepts_iff`: end-to-end determinization and
  complementation correctness.
-/

namespace Papers.arxiv_2401_06596

public section

/-! ### Nondeterministic and deterministic parity word automata -/

/-- A nondeterministic parity word automaton over alphabet `A` with `n` states and `d` priorities
`Fin d` (accepting iff the maximum infinitely-often priority is even). -/
structure NPW (A : Type*) (n d : ℕ) where
  /-- Set of initial states. -/
  init : Finset (Fin n)
  /-- Nondeterministic transition function returning the finite set of next states. -/
  step : Fin n → A → Finset (Fin n)
  /-- Priority assignment into `Fin d`. -/
  prio : Fin n → Fin d

/-- An infinite sequence `ρ : ℕ → Fin n` is a valid run of `P` on `w : ℕ → A`. -/
@[expose] def NPW.IsRun {A : Type*} {n d : ℕ} (P : NPW A n d) (w : ℕ → A)
    (ρ : ℕ → Fin n) : Prop :=
  ρ 0 ∈ P.init ∧ ∀ k, ρ (k + 1) ∈ P.step (ρ k) (w k)

/-- `P` accepts `w` iff it admits a run whose maximum infinitely-often priority is even. -/
@[expose] def NPW.Accepts {A : Type*} {n d : ℕ} (P : NPW A n d) (w : ℕ → A) : Prop :=
  ∃ ρ : ℕ → Fin n, P.IsRun w ρ ∧ ∃ c : Fin d, MaxInfPrio P.prio ρ c ∧ c.val % 2 = 0

/-- A deterministic parity word automaton over alphabet `A` with state type `Q` and priorities
`Fin d` (accepting iff the maximum infinitely-often priority is even). -/
structure DPW (A : Type*) (Q : Type*) (d : ℕ) where
  /-- Initial state. -/
  init : Q
  /-- Deterministic transition function. -/
  step : Q → A → Q
  /-- Priority assignment into `Fin d`. -/
  prio : Q → Fin d

/-- The unique infinite run of `D : DPW A Q d` on `w : ℕ → A`. -/
@[expose] def DPW.run {A Q : Type*} {d : ℕ} (D : DPW A Q d) (w : ℕ → A) : ℕ → Q
  | 0 => D.init
  | k + 1 => D.step (D.run w k) (w k)

/-- Zero-step equation for `DPW.run`. -/
@[simp] theorem DPW.run_zero {A Q : Type*} {d : ℕ} (D : DPW A Q d) (w : ℕ → A) :
    D.run w 0 = D.init :=
  rfl

/-- Successor-step equation for `DPW.run`. -/
@[simp] theorem DPW.run_succ {A Q : Type*} {d : ℕ} (D : DPW A Q d) (w : ℕ → A) (k : ℕ) :
    D.run w (k + 1) = D.step (D.run w k) (w k) :=
  rfl

/-- `D` accepts `w` iff the maximum priority occurring infinitely often along `D.run w` is even. -/
@[expose] def DPW.Accepts {A Q : Type*} {d : ℕ} (D : DPW A Q d) (w : ℕ → A) : Prop :=
  ∃ c : Fin d, MaxInfPrio D.prio (D.run w) c ∧ c.val % 2 = 0

/-! ### Step 1: Computable translation `NPW → NBA` -/

/-- Computable state-space equivalence `Fin n ⊕ (Fin n × Fin d) ≃ Fin (n + n * d)`. -/
def npwStateEquiv (n d : ℕ) : Fin n ⊕ (Fin n × Fin d) ≃ Fin (n + n * d) :=
  (Equiv.sumCongr (Equiv.refl (Fin n)) finProdFinEquiv).trans finSumFinEquiv

/-- Computable translation from a nondeterministic parity word automaton `P : NPW A n d` to an
equivalent nondeterministic Büchi word automaton `NBA A (n + n * d)`. -/
def npwToNBA {A : Type*} {n d : ℕ} (P : NPW A n d) : NBA A (n + n * d) where
  init := P.init.image fun q => npwStateEquiv n d (Sum.inl q)
  step s a :=
    match (npwStateEquiv n d).symm s with
    | Sum.inl q =>
        ((P.step q a).image fun q' => npwStateEquiv n d (Sum.inl q')) ∪
        (P.step q a).biUnion fun q' =>
          (Finset.univ.filter fun c : Fin d => c.val % 2 = 0 ∧ P.prio q' ≤ c).image
            fun c => npwStateEquiv n d (Sum.inr (q', c))
    | Sum.inr (q, c) =>
        ((P.step q a).filter fun q' => P.prio q' ≤ c).image
          fun q' => npwStateEquiv n d (Sum.inr (q', c))
  acc s :=
    match (npwStateEquiv n d).symm s with
    | Sum.inl _ => false
    | Sum.inr (q, c) => decide (P.prio q = c)

/-- Correctness of `npwToNBA`: `npwToNBA P` accepts `w` iff `P` accepts `w`. -/
theorem npwToNBA_accepts_iff {A : Type*} {n d : ℕ} (P : NPW A n d) (w : ℕ → A) :
    (npwToNBA P).Accepts w ↔ P.Accepts w := by
  let e := npwStateEquiv n d
  constructor
  · rintro ⟨σ, ⟨hσ0, hσstep⟩, hσinf⟩
    let u : ℕ → Fin n ⊕ (Fin n × Fin d) := fun k => e.symm (σ k)
    let ρ : ℕ → Fin n := fun k => match u k with | Sum.inl q => q | Sum.inr (q, _) => q
    have hu0 : ∃ q₀ ∈ P.init, u 0 = Sum.inl q₀ := by
      dsimp only [npwToNBA] at hσ0
      rcases Finset.mem_image.mp hσ0 with ⟨q₀, hq₀, hEq⟩
      exact ⟨q₀, hq₀, by dsimp only [u]; rw [← hEq]; exact e.symm_apply_apply _⟩
    have hρ0 : ρ 0 ∈ P.init := by
      rcases hu0 with ⟨q₀, hq₀, hu0_eq⟩; dsimp only [ρ]; rw [hu0_eq]; exact hq₀
    have hstep_u : ∀ k,
        ρ (k + 1) ∈ P.step (ρ k) (w k) ∧
        (∀ q c, u k = Sum.inr (q, c) →
          u (k + 1) = Sum.inr (ρ (k + 1), c) ∧ P.prio (ρ (k + 1)) ≤ c) ∧
        (∀ q q' c, u k = Sum.inl q → u (k + 1) = Sum.inr (q', c) →
          c.val % 2 = 0 ∧ P.prio q' ≤ c) := by
      intro k
      have hk := hσstep k
      dsimp only [npwToNBA] at hk
      change σ (k + 1) ∈ match u k with
        | Sum.inl q =>
            ((P.step q (w k)).image fun q' => e (Sum.inl q')) ∪
            (P.step q (w k)).biUnion fun q' =>
              (Finset.univ.filter fun c : Fin d => c.val % 2 = 0 ∧ P.prio q' ≤ c).image
                fun c => e (Sum.inr (q', c))
        | Sum.inr (q, c) =>
            ((P.step q (w k)).filter fun q' => P.prio q' ≤ c).image
              fun q' => e (Sum.inr (q', c)) at hk
      cases huk : u k with
      | inl q =>
        rw [huk] at hk
        rcases Finset.mem_union.mp hk with hleft | hright
        · rcases Finset.mem_image.mp hleft with ⟨q', hq', hEq⟩
          have huk1 : u (k + 1) = Sum.inl q' := by
            dsimp only [u]; rw [← hEq]; exact e.symm_apply_apply _
          refine ⟨by dsimp only [ρ]; rw [huk, huk1]; exact hq',
            (fun _ _ h => by cases h),
            (fun _ _ _ _ h => by rw [huk1] at h; cases h)⟩
        · rcases Finset.mem_biUnion.mp hright with ⟨q', hq', hmem⟩
          rcases Finset.mem_image.mp hmem with ⟨c, hc, hEq⟩
          rcases Finset.mem_filter.mp hc with ⟨_, hev, hle⟩
          have huk1 : u (k + 1) = Sum.inr (q', c) := by
            dsimp only [u]; rw [← hEq]; exact e.symm_apply_apply _
          refine ⟨by dsimp only [ρ]; rw [huk, huk1]; exact hq',
            (fun _ _ h => by cases h),
            (fun _ q'' c'' _ h => by
              rw [huk1] at h; cases h; exact ⟨hev, hle⟩)⟩
      | inr qc =>
        rcases qc with ⟨q, c⟩
        rw [huk] at hk
        rcases Finset.mem_image.mp hk with ⟨q', hq'f, hEq⟩
        rcases Finset.mem_filter.mp hq'f with ⟨hq', hle⟩
        have huk1 : u (k + 1) = Sum.inr (q', c) := by
          dsimp only [u]; rw [← hEq]; exact e.symm_apply_apply _
        have hρk1 : ρ (k + 1) = q' := by dsimp only [ρ]; rw [huk1]
        refine ⟨by dsimp only [ρ]; rw [huk, huk1]; exact hq',
          (fun q1 c1 h => by cases h; exact ⟨by rw [hρk1, huk1], by rw [hρk1]; exact hle⟩),
          (fun _ _ _ h _ => by cases h)⟩
    have hex_inr : ∃ k, (u k).isRight = true := by
      rcases hσinf 0 with ⟨k, _, hacc⟩
      dsimp only [npwToNBA] at hacc
      change (match u k with | Sum.inl _ => false | Sum.inr (q, c) => decide (P.prio q = c)) = true
        at hacc
      cases huk : u k with
      | inl _ => rw [huk] at hacc; cases hacc
      | inr _ => exact ⟨k, by simp [huk]⟩
    let k₁ := Nat.find hex_inr
    have hk₁_spec : (u k₁).isRight = true := Nat.find_spec hex_inr
    have hk₁_pos : 0 < k₁ := by
      by_contra h0
      have h0' : k₁ = 0 := by omega
      rcases hu0 with ⟨q₀, _, hu0_eq⟩
      rw [h0', hu0_eq] at hk₁_spec; cases hk₁_spec
    have hk₁_prev : (u (k₁ - 1)).isRight = false := by
      have hnot := Nat.find_min hex_inr (show k₁ - 1 < k₁ by omega)
      cases hv : (u (k₁ - 1)).isRight <;> simp_all
    cases huk₁ : u k₁ with
    | inl _ => rw [huk₁] at hk₁_spec; cases hk₁_spec
    | inr qc =>
      rcases qc with ⟨q₁, c⟩
      cases huprev : u (k₁ - 1) with
      | inr _ => rw [huprev] at hk₁_prev; cases hk₁_prev
      | inl qprev =>
        have hk₁_eq : k₁ - 1 + 1 = k₁ := by omega
        have ⟨hc_ev, hprio_k₁⟩ :=
          (hstep_u (k₁ - 1)).2.2 qprev q₁ c huprev (by rw [hk₁_eq]; exact huk₁)
        have hstay : ∀ j, u (k₁ + j) = Sum.inr (ρ (k₁ + j), c) ∧ P.prio (ρ (k₁ + j)) ≤ c := by
          intro j
          induction j with
          | zero =>
            have hρk₁ : ρ k₁ = q₁ := by dsimp only [ρ]; rw [huk₁]
            exact ⟨by simpa [hρk₁] using huk₁, by simpa [hρk₁] using hprio_k₁⟩
          | succ j ih =>
            have h1 := (hstep_u (k₁ + j)).2.1 (ρ (k₁ + j)) c ih.1
            simpa [Nat.add_assoc] using h1
        refine ⟨ρ, ⟨hρ0, fun k => (hstep_u k).1⟩, c, ⟨?_, k₁, ?_⟩, hc_ev⟩
        · intro K
          rcases hσinf (max K k₁) with ⟨k, hk, hacc⟩
          have hge_k₁ : k₁ ≤ k := le_trans (le_max_right _ _) hk
          have hk_eq : k₁ + (k - k₁) = k := by omega
          have huk_eq : u k = Sum.inr (ρ k, c) := by simpa [hk_eq] using (hstay (k - k₁)).1
          dsimp only [npwToNBA] at hacc
          change (match u k with
            | Sum.inl _ => false
            | Sum.inr (q, c') => decide (P.prio q = c')) = true at hacc
          rw [huk_eq] at hacc
          exact ⟨k, le_trans (le_max_left _ _) hk, decide_eq_true_eq.mp hacc⟩
        · intro k hk
          have hk_eq : k₁ + (k - k₁) = k := by omega
          simpa [hk_eq] using (hstay (k - k₁)).2
  · rintro ⟨ρ, ⟨hρ0, hρstep⟩, c, ⟨hinf, N, hN⟩, hc_ev⟩
    let σ : ℕ → Fin (n + n * d) := fun k =>
      if k ≤ N then e (Sum.inl (ρ k)) else e (Sum.inr (ρ k, c))
    refine ⟨σ, ⟨?_, fun k => ?_⟩, fun K => ?_⟩
    · dsimp only [σ, npwToNBA]
      simp only [Nat.zero_le, ↓reduceIte]
      exact Finset.mem_image.mpr ⟨ρ 0, hρ0, rfl⟩
    · dsimp only [npwToNBA]
      rcases lt_or_ge k N with hlt | hge
      · have hle : k ≤ N := le_of_lt hlt
        have hle1 : k + 1 ≤ N := hlt
        dsimp only [σ, e]; simp only [hle, hle1, ↓reduceIte, Equiv.symm_apply_apply]
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨ρ (k + 1), hρstep k, rfl⟩))
      · rcases eq_or_lt_of_le hge with rfl | hgt
        · dsimp only [σ, e]
          simp only [le_refl, Nat.not_succ_le_self, ↓reduceIte, Equiv.symm_apply_apply]
          refine Finset.mem_union.mpr (Or.inr (Finset.mem_biUnion.mpr ⟨ρ (N + 1), hρstep N, ?_⟩))
          refine Finset.mem_image.mpr ⟨c, ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc_ev, hN (N + 1) (by omega)⟩
        · have hnot : ¬ k ≤ N := by omega
          have hnot1 : ¬ k + 1 ≤ N := by omega
          dsimp only [σ, e]; simp only [hnot, hnot1, ↓reduceIte, Equiv.symm_apply_apply]
          refine Finset.mem_image.mpr ⟨ρ (k + 1), ?_, rfl⟩
          exact Finset.mem_filter.mpr ⟨hρstep k, hN (k + 1) (by omega)⟩
    · rcases hinf (max K (N + 1)) with ⟨k, hk, hprio⟩
      refine ⟨k, le_trans (le_max_left _ _) hk, ?_⟩
      have hnot : ¬ k ≤ N := by have := le_trans (le_max_right K (N + 1)) hk; omega
      dsimp only [npwToNBA, σ, e]
      simp only [hnot, ↓reduceIte, Equiv.symm_apply_apply, decide_eq_true_eq]
      exact hprio

/-! ### Step 2: Reindexing `DMA` and computable permutation enumeration -/

/-- Reindex a deterministic Muller automaton along an equivalence of state types. -/
def dmaReindex {A Q₁ Q₂ : Type*} [DecidableEq Q₁] (e : Q₁ ≃ Q₂) (M : DMA A Q₁) : DMA A Q₂ where
  init := e M.init
  step q a := e (M.step (e.symm q) a)
  acceptsSet S := M.acceptsSet (S.image e.symm)

private theorem dmaReindex_run {A Q₁ Q₂ : Type*} [DecidableEq Q₁] (e : Q₁ ≃ Q₂) (M : DMA A Q₁)
    (w : ℕ → A) (k : ℕ) : (dmaReindex e M).run w k = e (M.run w k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [DMA.run_succ, ih, DMA.run_succ]; dsimp only [dmaReindex]; rw [e.symm_apply_apply]

/-- Reindexing a `DMA` preserves its recognized ω-language. -/
theorem dmaReindex_accepts_iff {A Q₁ Q₂ : Type*} [DecidableEq Q₁]
    (e : Q₁ ≃ Q₂) (M : DMA A Q₁) (w : ℕ → A) :
    (dmaReindex e M).Accepts w ↔ M.Accepts w := by
  classical
  constructor
  · rintro ⟨S, hS, hacc⟩
    refine ⟨S.image e.symm, fun q => ?_, hacc⟩
    rw [Finset.mem_image]
    constructor
    · rintro ⟨q', hq', rfl⟩
      intro N
      rcases (hS q').mp hq' N with ⟨k, hk, heq⟩
      rw [dmaReindex_run] at heq
      exact ⟨k, hk, by rw [← heq, e.symm_apply_apply]⟩
    · intro hinf
      refine ⟨e q, (hS (e q)).mpr ?_, e.symm_apply_apply q⟩
      intro N
      rcases hinf N with ⟨k, hk, heq⟩
      exact ⟨k, hk, by rw [dmaReindex_run, heq]⟩
  · rintro ⟨S, hS, hacc⟩
    refine ⟨S.image e, fun q' => ?_, ?_⟩
    · rw [Finset.mem_image]
      constructor
      · rintro ⟨q, hq, rfl⟩ N
        rcases (hS q).mp hq N with ⟨k, hk, heq⟩
        exact ⟨k, hk, by rw [dmaReindex_run, heq]⟩
      · intro hinf
        refine ⟨e.symm q', (hS (e.symm q')).mpr ?_, e.apply_symm_apply q'⟩
        intro N
        rcases hinf N with ⟨k, hk, heq⟩
        rw [dmaReindex_run] at heq
        exact ⟨k, hk, by rw [← heq, e.symm_apply_apply]⟩
    · have himg : (S.image e).image e.symm = S := by
        ext q; simp
      dsimp only [dmaReindex]; rw [himg]; exact hacc

/-- Computable bijection `Equiv.Perm (Fin m) ≃ Fin m.factorial` via `Equiv.Perm.decomposeFin`. -/
def permEquivFin : ∀ m : ℕ, Equiv.Perm (Fin m) ≃ Fin m.factorial
  | 0 =>
      { toFun := fun _ => ⟨0, by decide⟩
        invFun := fun _ => Equiv.refl _
        left_inv := fun σ => by ext x; exact x.elim0
        right_inv := fun x => by fin_cases x; rfl }
  | m + 1 =>
      Equiv.Perm.decomposeFin.trans
        ((Equiv.prodCongr (Equiv.refl (Fin (m + 1))) (permEquivFin m)).trans finProdFinEquiv)

/-! ### Step 3: Latest Appearance Record (`DMA → DPW`) -/

/-- Cyclic permutation of `Fin m` that moves index `h` to `0`, shifts `0 .. h - 1` right by `1`,
and leaves indices `> h` fixed. In the LAR update `σ' = σ * moveToFront h`, slot `0` receives
`σ h`, slot `i` (`0 < i ≤ h`) receives `σ (i - 1)`, and slot `i > h` stays `σ i`. -/
def moveToFront {m : ℕ} (h : Fin m) : Equiv.Perm (Fin m) where
  toFun i :=
    if i.val = 0 then h
    else if i.val ≤ h.val then ⟨i.val - 1, by omega⟩
    else i
  invFun j :=
    if j = h then ⟨0, by have := h.isLt; omega⟩
    else if hlt : j.val < h.val then ⟨j.val + 1, by have := h.isLt; omega⟩
    else j
  left_inv i := by
    ext
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases hle : i.val ≤ h.val
      · have hne : (⟨i.val - 1, by omega⟩ : Fin m) ≠ h := by
          intro heq; have := congrArg Fin.val heq; dsimp only at this; omega
        have hlt : i.val - 1 < h.val := by omega
        simp only [h0, hle, ↓reduceIte, hne, hlt, ↓reduceDIte]
        omega
      · have hne : i ≠ h := by intro heq; subst heq; exact hle le_rfl
        have hlt : ¬ i.val < h.val := by omega
        simp [h0, hle, hne, hlt]
  right_inv j := by
    ext
    by_cases heq : j = h
    · subst heq; simp
    · by_cases hlt : j.val < h.val
      · have hne0 : j.val + 1 ≠ 0 := by omega
        have hle : j.val + 1 ≤ h.val := by omega
        simp only [heq, hlt, ↓reduceIte, ↓reduceDIte, hne0, hle]
        omega
      · have hne0 : j.val ≠ 0 := by
          intro h0; have : j.val = h.val := by omega
          exact heq (Fin.ext this)
        have hle : ¬ j.val ≤ h.val := by
          intro h1; exact heq (Fin.ext (by omega))
        simp [heq, hlt, hne0, hle]

private theorem moveToFront_zero {m : ℕ} (h : Fin m) (hm : 0 < m) :
    moveToFront h ⟨0, hm⟩ = h := by
  simp [moveToFront]

private theorem moveToFront_symm_self {m : ℕ} (h : Fin m) (hm : 0 < m) :
    (moveToFront h).symm h = ⟨0, hm⟩ := by
  ext; simp [moveToFront]

private theorem moveToFront_symm_lt {m : ℕ} {h j : Fin m} (hlt : j.val < h.val) :
    ((moveToFront h).symm j).val = j.val + 1 := by
  have hne : j ≠ h := fun heq => by subst heq; omega
  have hlt' : j < h := hlt
  simp [moveToFront, hne, hlt']

private theorem moveToFront_symm_gt {m : ℕ} {h j : Fin m} (hgt : h.val < j.val) :
    (moveToFront h).symm j = j := by
  have hne : j ≠ h := fun heq => by subst heq; omega
  have hnotlt' : ¬ j < h := not_lt_of_gt hgt
  simp [moveToFront, hne, hnotlt']

/-- Prefix set `{q | σ⁻¹(q) ≤ h}` of states appearing at or before hit index `h` in permutation
`σ`. -/
def larPrefixSet {m : ℕ} (σ : Equiv.Perm (Fin m)) (h : Fin m) : Finset (Fin m) :=
  Finset.univ.filter fun q : Fin m => σ.symm q ≤ h

/-- **Latest Appearance Record (LAR)** construction (`DMA → DPW`): given `M : DMA A (Fin m)` with
`0 < m`, builds an equivalent deterministic parity word automaton on state space
`Equiv.Perm (Fin m) × Fin m` with `2 * m + 2` priorities. -/
def dmaToDPW {A : Type*} {m : ℕ} (hm : 0 < m) (M : DMA A (Fin m)) :
    DPW A (Equiv.Perm (Fin m) × Fin m) (2 * m + 2) where
  init := (moveToFront M.init, ⟨0, hm⟩)
  step st a :=
    let q' := M.step (st.1 ⟨0, hm⟩) a
    let h' := st.1.symm q'
    (st.1 * moveToFront h', h')
  prio st :=
    if M.acceptsSet (larPrefixSet st.1 st.2) = true then
      ⟨2 * st.2.val + 2, by have := st.2.isLt; omega⟩
    else
      ⟨2 * st.2.val + 1, by have := st.2.isLt; omega⟩

/-- Correctness of the LAR construction: `dmaToDPW hm M` accepts `w` iff `M` accepts `w`. -/
theorem dmaToDPW_accepts_iff {A : Type*} {m : ℕ} (hm : 0 < m) (M : DMA A (Fin m)) (w : ℕ → A) :
    (dmaToDPW hm M).Accepts w ↔ M.Accepts w := by
  classical
  let D := dmaToDPW hm M
  let lar := D.run w
  let run := M.run w
  let pos (t : ℕ) (q : Fin m) : ℕ := ((lar t).1.symm q).val
  -- Invariant 1: slot `0` of `lar t` always holds `run t`.
  have hhead : ∀ t, (lar t).1 ⟨0, hm⟩ = run t := by
    intro t
    induction t with
    | zero =>
      dsimp only [lar, D, run]
      rw [DPW.run_zero, DMA.run_zero]
      dsimp only [dmaToDPW]
      exact moveToFront_zero M.init hm
    | succ t ih =>
      dsimp only [lar, D, run]
      rw [DPW.run_succ, DMA.run_succ]
      dsimp only [dmaToDPW]
      change ((lar t).1 * moveToFront ((lar t).1.symm (M.step ((lar t).1 ⟨0, hm⟩) (w t)))) ⟨0, hm⟩ =
        M.step (run t) (w t)
      rw [Equiv.Perm.mul_apply, moveToFront_zero _ hm, Equiv.apply_symm_apply, ih]
  -- One-step hit index and position evolution.
  have hhit_succ : ∀ t, (lar (t + 1)).2 = (lar t).1.symm (run (t + 1)) := by
    intro t
    change (D.step (lar t) (w t)).2 = (lar t).1.symm (M.step (run t) (w t))
    dsimp only [D, dmaToDPW]; rw [hhead t]
  have hperm_succ : ∀ t,
      (lar (t + 1)).1 = (lar t).1 * moveToFront ((lar t).1.symm (run (t + 1))) := by
    intro t
    change (D.step (lar t) (w t)).1 =
      (lar t).1 * moveToFront ((lar t).1.symm (M.step (run t) (w t)))
    dsimp only [D, dmaToDPW]; rw [hhead t]
  have hpos_eq : ∀ t, pos t (run t) = 0 := by
    intro t
    dsimp only [pos]
    rw [← hhead t, Equiv.symm_apply_apply]
  have hpos_step : ∀ t q,
      (q = run (t + 1) → pos (t + 1) q = 0) ∧
      (pos t q < pos t (run (t + 1)) → pos (t + 1) q = pos t q + 1) ∧
      (pos t (run (t + 1)) < pos t q → pos (t + 1) q = pos t q) := by
    intro t q
    have hsymm : (lar (t + 1)).1.symm q =
        (moveToFront ((lar t).1.symm (run (t + 1)))).symm ((lar t).1.symm q) := by
      rw [hperm_succ t, Equiv.Perm.mul_def, Equiv.symm_trans_apply]
    refine ⟨fun hq => by subst hq; exact hpos_eq (t + 1), fun hlt => ?_, fun hgt => ?_⟩
    · dsimp only [pos]; rw [hsymm]; exact moveToFront_symm_lt hlt
    · dsimp only [pos]; rw [hsymm, moveToFront_symm_gt hgt]
  -- The exact finite set `S` of infinitely-often visited states of `M.run w`.
  let S : Finset (Fin m) := Finset.univ.filter fun q => OccursInfOften run q
  have hS_iff : ∀ q, q ∈ S ↔ OccursInfOften run q := fun q => by simp [S]
  have hS_fin : ∃ N₀, ∀ t ≥ N₀, run t ∈ S := by
    have hnot : ∀ q : Fin m, q ∉ S → ∃ N, ∀ t ≥ N, run t ≠ q := by
      intro q hq
      have hno : ¬ OccursInfOften run q := fun h => hq ((hS_iff q).mpr h)
      rw [occursInfOften_iff] at hno; push Not at hno; exact hno
    choose Bnd hBnd using fun q : {q : Fin m // q ∉ S} => hnot q.1 q.2
    refine ⟨Finset.univ.sup Bnd, fun t ht => ?_⟩
    by_contra hnotS
    exact hBnd ⟨run t, hnotS⟩ t (le_trans (Finset.le_sup (Finset.mem_univ _)) ht) rfl
  rcases hS_fin with ⟨N₀, hN₀⟩
  have hS_ne : S.Nonempty := ⟨run N₀, hN₀ N₀ le_rfl⟩
  let k : ℕ := S.card
  have hk_pos : 1 ≤ k := Finset.one_le_card.mpr hS_ne
  have hk_le : k ≤ m := by
    have := Finset.card_le_card (Finset.subset_univ S)
    simpa [k] using this
  -- Once `q₁ ∈ S` is visited at `t₀ ≥ N₀`, `pos t q₁ < pos t q₂` for all `q₂ ∉ S` and `t ≥ t₀`.
  have hrel_order : ∀ q₁ ∈ S, ∀ q₂ ∉ S, ∀ t₀ ≥ N₀, run t₀ = q₁ →
      ∀ t ≥ t₀, pos t q₁ < pos t q₂ := by
    intro q₁ hq₁ q₂ hq₂ t₀ ht₀ hrun_t₀ t ht
    rcases Nat.exists_eq_add_of_le ht with ⟨d, rfl⟩
    clear ht
    induction d with
    | zero =>
      have h0 : pos (t₀ + 0) q₁ = 0 := by simpa [hrun_t₀] using hpos_eq t₀
      have hne : q₁ ≠ q₂ := fun heq => hq₂ (heq ▸ hq₁)
      have hne_pos : pos (t₀ + 0) q₂ ≠ 0 := by
        intro h02
        have hEq : (lar (t₀ + 0)).1.symm q₁ = (lar (t₀ + 0)).1.symm q₂ :=
          Fin.ext (by dsimp only [pos] at h0 h02; omega)
        exact hne ((lar (t₀ + 0)).1.symm.injective hEq)
      omega
    | succ d ih =>
      have hu_ge : t₀ + d ≥ N₀ := by omega
      have hq'_in : run (t₀ + d + 1) ∈ S := hN₀ (t₀ + d + 1) (by omega)
      have hq'_ne2 : run (t₀ + d + 1) ≠ q₂ := fun heq => hq₂ (heq ▸ hq'_in)
      have hstep1 := hpos_step (t₀ + d) q₁
      have hstep2 := hpos_step (t₀ + d) q₂
      change pos (t₀ + d + 1) q₁ < pos (t₀ + d + 1) q₂
      by_cases hq1 : q₁ = run (t₀ + d + 1)
      · rw [hstep1.1 hq1]
        have hne_pos : pos (t₀ + d + 1) q₂ ≠ 0 := by
          intro h02
          have hEq : (lar (t₀ + d + 1)).1.symm q₁ = (lar (t₀ + d + 1)).1.symm q₂ :=
            Fin.ext (by rw [← hpos_eq (t₀ + d + 1), ← hq1] at h02; exact h02.symm)
          exact hq'_ne2 (hq1 ▸ (lar (t₀ + d + 1)).1.symm.injective hEq)
        omega
      · have hne1 : pos (t₀ + d) q₁ ≠ pos (t₀ + d) (run (t₀ + d + 1)) := fun h =>
          hq1 ((lar (t₀ + d)).1.symm.injective (Fin.ext h))
        have hne2 : pos (t₀ + d) q₂ ≠ pos (t₀ + d) (run (t₀ + d + 1)) := fun h =>
          hq'_ne2 ((lar (t₀ + d)).1.symm.injective (Fin.ext h.symm))
        rcases lt_or_gt_of_ne hne1 with hlt1 | hgt1
        · rcases lt_or_gt_of_ne hne2 with hlt2 | hgt2
          · rw [hstep1.2.1 hlt1, hstep2.2.1 hlt2]; omega
          · rw [hstep1.2.1 hlt1, hstep2.2.2 hgt2]; omega
        · have hgt2 : pos (t₀ + d) (run (t₀ + d + 1)) < pos (t₀ + d) q₂ := by omega
          rw [hstep1.2.2 hgt1, hstep2.2.2 hgt2]; exact ih
  -- Pick `N₁ ≥ N₀` by which every `q ∈ S` has been visited at least once since `N₀`.
  have hvisit_all : ∃ N₁ ≥ N₀, ∀ q ∈ S, ∃ t, N₀ ≤ t ∧ t ≤ N₁ ∧ run t = q := by
    choose tv htv_ge htv_eq using fun q : {q // q ∈ S} => ((hS_iff q.1).mp q.2) N₀
    refine ⟨max N₀ (S.attach.sup tv), le_max_left _ _, fun q hq => ?_⟩
    refine ⟨tv ⟨q, hq⟩, htv_ge ⟨q, hq⟩,
      le_trans (Finset.le_sup (Finset.mem_attach _ ⟨q, hq⟩)) (le_max_right _ _), htv_eq ⟨q, hq⟩⟩
  rcases hvisit_all with ⟨N₁, hN₁_ge, hN₁⟩
  -- For all `t ≥ N₁`, the first `k` slots of `lar t` are EXACTLY `S`!
  let A_front : Finset (Fin m) := Finset.univ.filter fun i : Fin m => i.val < k
  have hA_front_card : A_front.card = k := by
    let emb : Fin k → Fin m := fun i => ⟨i.val, by omega⟩
    have hbij : A_front = (Finset.univ : Finset (Fin k)).image emb := by
      ext i; simp only [A_front, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        emb]
      constructor
      · intro hi; exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩
      · rintro ⟨j, hEq⟩; rw [← hEq]; exact j.isLt
    have hinj : Function.Injective emb := fun a b h =>
      Fin.ext (congrArg (Fin.val : Fin m → ℕ) h)
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  have hfront : ∀ t ≥ N₁, ∀ q : Fin m, pos t q < k ↔ q ∈ S := by
    intro t ht q
    have hlt_all : ∀ q₁ ∈ S, ∀ q₂ ∉ S, pos t q₁ < pos t q₂ := by
      intro q₁ hq₁ q₂ hq₂
      rcases hN₁ q₁ hq₁ with ⟨t₀, ht₀1, ht₀2, hr0⟩
      exact hrel_order q₁ hq₁ q₂ hq₂ t₀ ht₀1 hr0 t (le_trans ht₀2 ht)
    have hS_lt : ∀ q₁ ∈ S, pos t q₁ < k := by
      intro q₁ hq₁
      by_contra hge
      let B : Finset (Fin m) := S.image (lar t).1.symm
      have hB_card : B.card = k := Finset.card_image_of_injective S (lar t).1.symm.injective
      have hB_not_sub : ¬ B ⊆ A_front := by
        intro hsub
        have hmem : (lar t).1.symm q₁ ∈ A_front := hsub (Finset.mem_image_of_mem _ hq₁)
        exact hge (Finset.mem_filter.mp hmem).2
      have hA_not_sub : ¬ A_front ⊆ B := by
        intro hsub
        have hEq := Finset.eq_of_subset_of_card_le hsub (by omega)
        exact hB_not_sub (hEq ▸ subset_rfl)
      rcases Finset.not_subset.mp hA_not_sub with ⟨i, hiA, hiB⟩
      have hq₂_notS : (lar t).1 i ∉ S := fun hmem =>
        hiB (Finset.mem_image.mpr ⟨(lar t).1 i, hmem, Equiv.symm_apply_apply _ i⟩)
      have hpos_q₂ : pos t ((lar t).1 i) = i.val := by
        dsimp only [pos]; rw [Equiv.symm_apply_apply]
      have hi_lt : i.val < k := (Finset.mem_filter.mp hiA).2
      have := hlt_all q₁ hq₁ ((lar t).1 i) hq₂_notS
      omega
    constructor
    · intro hlt
      by_contra hnotS
      let B : Finset (Fin m) := S.image (lar t).1.symm
      have hB_sub : B ⊆ A_front := by
        intro i hi
        rcases Finset.mem_image.mp hi with ⟨q₁, hq₁, rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS_lt q₁ hq₁⟩
      have hB_card : B.card = k := Finset.card_image_of_injective S (lar t).1.symm.injective
      have hBA : B = A_front := Finset.eq_of_subset_of_card_le hB_sub (by omega)
      have hmem : (lar t).1.symm q ∈ B := by
        rw [hBA]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
      rcases Finset.mem_image.mp hmem with ⟨q₁, hq₁, hEq⟩
      exact hnotS ((lar t).1.symm.injective hEq ▸ hq₁)
    · exact hS_lt q
  -- After `N₁`, every hit index satisfies `(lar t).2.val ≤ k - 1`, and equals `k - 1` iff prefix=S.
  have hhit_le : ∀ t ≥ N₁ + 1, (lar t).2.val ≤ k - 1 := by
    intro t ht
    have ht_eq : (t - 1) + 1 = t := by omega
    rw [← ht_eq, hhit_succ (t - 1)]
    have hr : run ((t - 1) + 1) ∈ S := hN₀ _ (by omega)
    have hlt := (hfront (t - 1) (by omega) (run ((t - 1) + 1))).mpr hr
    dsimp only [pos] at hlt; omega
  have hprefix_eq : ∀ t ≥ N₁ + 1, (lar t).2.val = k - 1 →
      larPrefixSet (lar t).1 (lar t).2 = S := by
    intro t ht hval
    ext q
    simp only [larPrefixSet, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, hval]
    rw [← hfront t (by omega) q]
    dsimp only [pos]; omega
  -- Hit index `k - 1` occurs infinitely often!
  have hhit_inf : ∀ T ≥ N₁, ∃ t ≥ T + 1, (lar t).2.val = k - 1 := by
    intro T hT
    let idxLast : Fin m := ⟨k - 1, by omega⟩
    let q_last : Fin m := (lar T).1 idxLast
    have hq_last_in : q_last ∈ S := by
      rw [← hfront T hT q_last]; dsimp only [pos, q_last]
      rw [Equiv.symm_apply_apply]; dsimp only [idxLast]; omega
    have hex : ∃ d : ℕ, run (T + 1 + d) = q_last := by
      rcases (hS_iff q_last).mp hq_last_in (T + 1) with ⟨t, ht, hrt⟩
      exact ⟨t - (T + 1), by simpa [show T + 1 + (t - (T + 1)) = t by omega] using hrt⟩
    let d := Nat.find hex
    have hd_spec : run (T + 1 + d) = q_last := Nat.find_spec hex
    have hstay_last : ∀ j ≤ d, pos (T + j) q_last = k - 1 := by
      intro j
      induction j with
      | zero =>
        intro _; simp only [Nat.add_zero, pos, q_last, Equiv.symm_apply_apply, idxLast]
      | succ j ih =>
        intro hj
        have hlt_d : j < d := by omega
        have hne : run (T + j + 1) ≠ q_last := by
          have := Nat.find_min hex hlt_d
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using this
        have hr_in : run (T + j + 1) ∈ S := hN₀ _ (by omega)
        have hpos_r_lt : pos (T + j) (run (T + j + 1)) < k :=
          (hfront (T + j) (by omega) _).mpr hr_in
        have hpos_last : pos (T + j) q_last = k - 1 := ih (by omega)
        have hne_pos : pos (T + j) (run (T + j + 1)) ≠ pos (T + j) q_last := fun h =>
          hne ((lar (T + j)).1.symm.injective (Fin.ext h))
        have hgt : pos (T + j) (run (T + j + 1)) < pos (T + j) q_last := by omega
        have h1 := (hpos_step (T + j) q_last).2.2 hgt
        simpa [Nat.add_assoc, hpos_last] using h1
    refine ⟨T + d + 1, by omega, ?_⟩
    rw [hhit_succ (T + d)]
    have h1 : run (T + d + 1) = q_last := by simpa [Nat.add_assoc, Nat.add_comm d 1] using hd_spec
    rw [h1]
    exact hstay_last d le_rfl
  -- Compute exact `MaxInfPrio` of `D.prio ∘ lar`!
  let cMax : Fin (2 * m + 2) :=
    if M.acceptsSet S = true then ⟨2 * (k - 1) + 2, by omega⟩
    else ⟨2 * (k - 1) + 1, by omega⟩
  have hmax_lar : MaxInfPrio D.prio lar cMax := by
    refine ⟨fun K => ?_, N₁ + 1, fun t ht => ?_⟩
    · rcases hhit_inf (max K N₁) (le_max_right _ _) with ⟨t, ht, hval⟩
      refine ⟨t, by have := le_max_left K N₁; omega, ?_⟩
      have hp := hprefix_eq t (by have := le_max_right K N₁; omega) hval
      dsimp only [D, dmaToDPW, cMax]
      rw [hp]; split_ifs <;> (ext; simp [hval])
    · have hle := hhit_le t ht
      rcases eq_or_lt_of_le hle with heq | hlt
      · have hp := hprefix_eq t ht heq
        dsimp only [D, dmaToDPW, cMax]
        rw [hp]; split_ifs <;> simp [heq]
      · dsimp only [D, dmaToDPW, cMax]
        split_ifs <;> simp [Fin.le_def] <;> omega
  -- Conclude equivalence!
  constructor
  · rintro ⟨c, hc_max, hc_ev⟩
    have hc_eq : c = cMax := (exists_unique_maxInfPrio D.prio lar).unique hc_max hmax_lar
    subst hc_eq
    refine ⟨S, hS_iff, ?_⟩
    by_contra hnot
    have hfalse : M.acceptsSet S = false := by cases h : M.acceptsSet S <;> simp_all
    dsimp only [cMax] at hc_ev
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hc_ev
    omega
  · rintro ⟨S', hS'_iff, hS'_acc⟩
    have hSS' : S = S' := by
      ext q; rw [hS_iff, hS'_iff]
    rw [← hSS'] at hS'_acc
    refine ⟨cMax, hmax_lar, ?_⟩
    dsimp only [cMax]
    simp only [hS'_acc, ↓reduceIte]
    omega

/-! ### Step 4: `DPW` reindexing, complementation, and end-to-end `NPW → DPW` -/

/-- Reindex a deterministic parity word automaton along an equivalence of state types. -/
def dpwReindex {A Q₁ Q₂ : Type*} {d : ℕ} (e : Q₁ ≃ Q₂) (D : DPW A Q₁ d) : DPW A Q₂ d where
  init := e D.init
  step q a := e (D.step (e.symm q) a)
  prio q := D.prio (e.symm q)

private theorem dpwReindex_run {A Q₁ Q₂ : Type*} {d : ℕ} (e : Q₁ ≃ Q₂) (D : DPW A Q₁ d)
    (w : ℕ → A) (k : ℕ) : (dpwReindex e D).run w k = e (D.run w k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [DPW.run, ih, DPW.run]; dsimp only [dpwReindex]; rw [e.symm_apply_apply]

/-- Reindexing a `DPW` preserves its recognized ω-language. -/
theorem dpwReindex_accepts_iff {A Q₁ Q₂ : Type*} {d : ℕ} (e : Q₁ ≃ Q₂) (D : DPW A Q₁ d)
    (w : ℕ → A) : (dpwReindex e D).Accepts w ↔ D.Accepts w := by
  have hprio : ∀ k, (dpwReindex e D).prio ((dpwReindex e D).run w k) = D.prio (D.run w k) := by
    intro k; rw [dpwReindex_run]; dsimp only [dpwReindex]; rw [e.symm_apply_apply]
  dsimp only [DPW.Accepts]
  simp only [maxInfPrio_iff, hprio]

/-- Computable complementation of a deterministic parity word automaton by shifting every priority
up by `1` (inverting even/odd parity). -/
def DPW.complement {A Q : Type*} {d : ℕ} (D : DPW A Q d) : DPW A Q (d + 1) where
  init := D.init
  step := D.step
  prio q := ⟨(D.prio q).val + 1, by have := (D.prio q).isLt; omega⟩

private theorem DPW.complement_run {A Q : Type*} {d : ℕ} (D : DPW A Q d) (w : ℕ → A) (k : ℕ) :
    D.complement.run w k = D.run w k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [DPW.run, ih, DPW.run]; rfl

/-- Correctness of `DPW.complement`: `D.complement` accepts `w` iff `D` does not accept `w`. -/
theorem DPW.complement_accepts_iff {A Q : Type*} {d : ℕ} (D : DPW A Q d) (w : ℕ → A) :
    D.complement.Accepts w ↔ ¬ D.Accepts w := by
  rcases exists_unique_maxInfPrio D.prio (D.run w) with ⟨c, hc_max, hc_uniq⟩
  have hc_shift : MaxInfPrio D.complement.prio (D.complement.run w) ⟨c.val + 1, by omega⟩ := by
    refine ⟨fun N => ?_, ?_⟩
    · rcases hc_max.1 N with ⟨k, hk, heq⟩
      refine ⟨k, hk, ?_⟩
      dsimp only; rw [DPW.complement_run]; dsimp only [DPW.complement]; ext; simp [heq]
    · rcases hc_max.2 with ⟨N, hN⟩
      refine ⟨N, fun k hk => ?_⟩
      rw [DPW.complement_run]; dsimp only [DPW.complement]
      have := hN k hk; simp only [Fin.le_def] at this ⊢; omega
  constructor
  · rintro ⟨c', hc'_max, hc'_ev⟩ ⟨c₁, hc₁_max, hc₁_ev⟩
    have h1 : c₁ = c := hc_uniq c₁ hc₁_max
    have h2 : c' = ⟨c.val + 1, by omega⟩ :=
      (exists_unique_maxInfPrio D.complement.prio (D.complement.run w)).unique hc'_max hc_shift
    rw [h1] at hc₁_ev; rw [h2] at hc'_ev; dsimp only at hc'_ev; omega
  · intro hnot
    have hodd : c.val % 2 = 1 := by
      by_contra hne
      have hev : c.val % 2 = 0 := by omega
      exact hnot ⟨c, hc_max, hev⟩
    exact ⟨⟨c.val + 1, by omega⟩, hc_shift, by dsimp only; omega⟩

/-- Every `SafraState n` type is nonempty (`⟨none, trivial⟩`), hence `0 < safraStateCount n`. -/
theorem safraStateCount_pos (n : ℕ) : 0 < safraStateCount n :=
  Nat.pos_of_ne_zero fun h => by
    have hlt := ((safraStateEquivFin n) ⟨none, trivial⟩).isLt
    omega

/-- Computable determinization of a nondeterministic parity word automaton `P : NPW A n d` into a
deterministic parity word automaton with state space `Fin M` and priority count `D`. -/
def npwToDPW {A : Type*} {n d : ℕ} (P : NPW A n d) : Σ (M D : ℕ), DPW A (Fin M) D :=
  let B := npwToNBA P
  let M_safra := nbaToDMA B
  let m := safraStateCount (n + n * d)
  let hm : 0 < m := safraStateCount_pos (n + n * d)
  let M_fin := dmaReindex (safraStateEquivFin (n + n * d)) M_safra
  let D_lar := dmaToDPW hm M_fin
  let e_lar : Equiv.Perm (Fin m) × Fin m ≃ Fin (m.factorial * m) :=
    (Equiv.prodCongr (permEquivFin m) (Equiv.refl (Fin m))).trans finProdFinEquiv
  ⟨m.factorial * m, 2 * m + 2, dpwReindex e_lar D_lar⟩

/-- Correctness of `npwToDPW`: the determinized `DPW` recognizes the exact same ω-language as `P`.
-/
theorem npwToDPW_accepts_iff {A : Type*} {n d : ℕ} (P : NPW A n d) (w : ℕ → A) :
    (npwToDPW P).2.2.Accepts w ↔ P.Accepts w := by
  dsimp only [npwToDPW]
  rw [dpwReindex_accepts_iff, dmaToDPW_accepts_iff, dmaReindex_accepts_iff,
    nbaToDMA_accepts_iff, npwToNBA_accepts_iff]

/-- Computable complementation of a nondeterministic parity word automaton `P : NPW A n d` into a
deterministic parity word automaton with state space `Fin M` and priority count `D`. -/
def npwComplementToDPW {A : Type*} {n d : ℕ} (P : NPW A n d) : Σ (M D : ℕ), DPW A (Fin M) D :=
  let res := npwToDPW P
  ⟨res.1, res.2.1 + 1, res.2.2.complement⟩

/-- Correctness of `npwComplementToDPW`: the returned `DPW` accepts `w` iff `P` rejects `w`. -/
theorem npwComplementToDPW_accepts_iff {A : Type*} {n d : ℕ} (P : NPW A n d) (w : ℕ → A) :
    (npwComplementToDPW P).2.2.Accepts w ↔ ¬ P.Accepts w := by
  dsimp only [npwComplementToDPW]
  rw [DPW.complement_accepts_iff, npwToDPW_accepts_iff]

end

end Papers.arxiv_2401_06596
