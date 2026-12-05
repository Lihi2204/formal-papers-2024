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

public import Mathlib.Data.Set.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Positional Determinacy of Parity Games on Arbitrary Arenas

This module establishes the game-theoretic core needed for our unconditional proof of Rabin's Tree
Theorem in `arXiv:2401.06596`: **positional (memoryless) determinacy of
parity games on arbitrary (finite or infinite) arenas** with finitely many priorities `Fin d`,
proved by Zielonka's transfinite induction on `d` using Hartogs stabilization.

## Main definitions

- `OccursInfOften`, `MaxInfPrio`: infinitary priority condition on plays.
- `TotalParityGame`: total two-player parity game on an arbitrary vertex set `V` with priorities
  in `Fin d` (Eve = `false` wins iff the maximum priority occurring infinitely often is even;
  Adam = `true` wins iff it is odd).
- `TotalParityGame.IsPlay`, `TotalParityGame.IsStrategy`, `TotalParityGame.FollowsStrategy`,
  `TotalParityGame.ParityWins`, `TotalParityGame.WinsFrom`, `TotalParityGame.PlayerWins`.

## Main results

- `exists_unique_maxInfPrio`: every play in a nonempty priority range `Fin d` has a unique maximum
  priority occurring infinitely often.
- `TotalParityGame.parityWins_not_iff`: Eve and Adam have complementary winning conditions.
- `TotalParityGame.not_both_playerWins`: both players cannot simultaneously have positional
  winning strategies from the same vertex.
- `TotalParityGame.positional_determinacy`: every total parity game with `d` priorities on an
  arbitrary arena `V` is positionally determined (Emerson–Jutla 1991, Mostowski 1991, Zielonka
  1998).
-/

public section

namespace Papers.arxiv_2401_06596

/-! ### Total parity games and winning conditions -/

/-- A value `a` occurs infinitely often in a sequence `f : ℕ → α`. -/
@[expose] def OccursInfOften {α : Type*} (f : ℕ → α) (a : α) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, f n = a

/-- Characterization of `OccursInfOften`. -/
theorem occursInfOften_iff {α : Type*} {f : ℕ → α} {a : α} :
    OccursInfOften f a ↔ ∀ N : ℕ, ∃ n ≥ N, f n = a :=
  Iff.rfl

/-- `c : Fin d` is the maximum priority occurring infinitely often along `π`. -/
@[expose] def MaxInfPrio {V : Type*} {d : ℕ} (prio : V → Fin d) (π : ℕ → V) (c : Fin d) : Prop :=
  OccursInfOften (fun n => prio (π n)) c ∧ ∃ N : ℕ, ∀ n ≥ N, prio (π n) ≤ c

/-- Characterization of `MaxInfPrio`. -/
theorem maxInfPrio_iff {V : Type*} {d : ℕ} {prio : V → Fin d} {π : ℕ → V} {c : Fin d} :
    MaxInfPrio prio π c ↔
      OccursInfOften (fun n => prio (π n)) c ∧ ∃ N : ℕ, ∀ n ≥ N, prio (π n) ≤ c :=
  Iff.rfl

/-- A total two-player parity game on an arbitrary vertex set `V` with priorities in `Fin d`.
`owner v = false` means Eve (Player 0) moves at `v`; `owner v = true` means Adam (Player 1)
moves at `v`. -/
structure TotalParityGame (V : Type*) (d : ℕ) where
  /-- Player owning each vertex (`false` = Eve, `true` = Adam). -/
  owner : V → Bool
  /-- Directed edge relation. -/
  edge : V → V → Prop
  /-- Priority assignment into `Fin d`. -/
  prio : V → Fin d
  /-- Every vertex has at least one outgoing edge. -/
  total : ∀ v, ∃ w, edge v w

/-- An infinite sequence `π : ℕ → V` is a valid play in `G`. -/
@[expose] def TotalParityGame.IsPlay {V : Type*} {d : ℕ} (G : TotalParityGame V d)
    (π : ℕ → V) : Prop :=
  ∀ n, G.edge (π n) (π (n + 1))

/-- A positional strategy `σ : V → V` for player `p` is valid if it picks a legal edge at every
vertex owned by `p`. -/
@[expose] def TotalParityGame.IsStrategy {V : Type*} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    (σ : V → V) : Prop :=
  ∀ v, G.owner v = p → G.edge v (σ v)

/-- A play `π` conforms to positional strategy `σ` for player `p`. -/
@[expose] def TotalParityGame.FollowsStrategy {V : Type*} {d : ℕ} (G : TotalParityGame V d)
    (p : Bool) (σ : V → V) (π : ℕ → V) : Prop :=
  G.IsPlay π ∧ ∀ n, G.owner (π n) = p → π (n + 1) = σ (π n)

/-- Winning condition for player `p`: the maximum priority occurring infinitely often has parity
matching `p` (`even` for Eve `false`, `odd` for Adam `true`). -/
@[expose] def TotalParityGame.ParityWins {V : Type*} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    (π : ℕ → V) : Prop :=
  ∃ c : Fin d, MaxInfPrio G.prio π c ∧ (c.val % 2 = 1 ↔ p = true)

/-- Positional strategy `σ` is winning for player `p` from starting vertex `v₀`. -/
@[expose] def TotalParityGame.WinsFrom {V : Type*} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    (σ : V → V) (v₀ : V) : Prop :=
  G.IsStrategy p σ ∧ ∀ π, π 0 = v₀ → G.FollowsStrategy p σ π → G.ParityWins p π

/-- Player `p` has a positional winning strategy from vertex `v₀`. -/
@[expose] def TotalParityGame.PlayerWins {V : Type*} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    (v₀ : V) : Prop :=
  ∃ σ, G.WinsFrom p σ v₀

/-! ### Basic lemmas on `MaxInfPrio` and `ParityWins` -/

/-- Every sequence into `Fin d` has a unique maximum infinitely-often value. -/
theorem exists_unique_maxInfPrio {V : Type*} {d : ℕ} (prio : V → Fin d)
    (π : ℕ → V) : ∃! c : Fin d, MaxInfPrio prio π c := by
  classical
  let f : ℕ → Fin d := fun n => prio (π n)
  let S : Finset (Fin d) := Finset.univ.filter fun c => OccursInfOften f c
  have hSne : S.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hfin : ∀ c : Fin d, ∃ N : ℕ, ∀ n ≥ N, f n ≠ c := by
      intro c
      have hnot : ¬ OccursInfOften f c := fun h =>
        (hemp ▸ Finset.notMem_empty c) (Finset.mem_filter.mpr ⟨Finset.mem_univ c, h⟩)
      unfold OccursInfOften at hnot
      push Not at hnot
      exact hnot
    choose bound hbound using hfin
    let M : ℕ := Finset.univ.sup bound
    have hne : f M ≠ f M := hbound (f M) M (Finset.le_sup (f := bound) (Finset.mem_univ (f M)))
    exact hne rfl
  let c : Fin d := S.max' hSne
  have hcS : c ∈ S := Finset.max'_mem S hSne
  have hcInf : OccursInfOften f c := (Finset.mem_filter.mp hcS).2
  have hgtFin : ∀ c' : Fin d, c < c' → ∃ N : ℕ, ∀ n ≥ N, f n ≠ c' := by
    intro c' hlt
    have hnot : ¬ OccursInfOften f c' := fun h =>
      not_lt_of_ge (Finset.le_max' S c' (Finset.mem_filter.mpr ⟨Finset.mem_univ c', h⟩)) hlt
    unfold OccursInfOften at hnot
    push Not at hnot
    exact hnot
  let hi : Finset (Fin d) := Finset.univ.filter fun c' => c < c'
  have hbound : ∃ N : ℕ, ∀ c' ∈ hi, ∀ n ≥ N, f n ≠ c' := by
    have hch : ∀ c' : Fin d, ∃ N : ℕ, c < c' → ∀ n ≥ N, f n ≠ c' := by
      intro c'
      by_cases hlt : c < c'
      · rcases hgtFin c' hlt with ⟨N, hN⟩
        exact ⟨N, fun _ => hN⟩
      · exact ⟨0, fun h => absurd h hlt⟩
    choose B hB using hch
    refine ⟨hi.sup B, fun c' hc' n hn => ?_⟩
    exact hB c' (Finset.mem_filter.mp hc').2 n (le_trans (Finset.le_sup hc') hn)
  rcases hbound with ⟨N, hN⟩
  refine ⟨c, ⟨hcInf, N, fun n hn => ?_⟩, ?_⟩
  · by_contra hnotle
    have hlt : c < f n := lt_of_not_ge hnotle
    exact hN (f n) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) n hn rfl
  · rintro c' ⟨hc'Inf, N', hN'⟩
    apply le_antisymm
    · rcases hc'Inf N with ⟨n, hn, heq⟩
      by_contra hnotle
      have hlt : c < c' := lt_of_not_ge hnotle
      exact hN c' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩) n hn heq
    · rcases hcInf N' with ⟨n, hn, heq⟩
      exact heq ▸ hN' n hn

/-- Winning is complementary between `p` and `!p` on any play. -/
theorem TotalParityGame.parityWins_not_iff {V : Type*} {d : ℕ}
    (G : TotalParityGame V d) (p : Bool) (π : ℕ → V) :
    G.ParityWins (!p) π ↔ ¬ G.ParityWins p π := by
  rcases exists_unique_maxInfPrio G.prio π with ⟨c, hc, huniq⟩
  constructor
  · rintro ⟨c₁, hc₁, hp₁⟩ ⟨c₂, hc₂, hp₂⟩
    have h1 : c₁ = c := huniq c₁ hc₁
    have h2 : c₂ = c := huniq c₂ hc₂
    subst h1; subst h2
    cases p <;> simp at hp₁ hp₂ <;> omega
  · intro hnot
    refine ⟨c, hc, ?_⟩
    cases p with
    | false =>
      simp only [Bool.not_false, iff_true]
      by_contra hne
      have heven : c.val % 2 = 0 := by omega
      apply hnot
      exact ⟨c, hc, by simp [heven]⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, iff_false]
      intro hodd
      apply hnot
      exact ⟨c, hc, by simp [hodd]⟩

/-- Shifting a play by a finite prefix `k` preserves `ParityWins`. -/
theorem TotalParityGame.parityWins_shift {V : Type*} {d : ℕ} (G : TotalParityGame V d)
    (p : Bool) (π : ℕ → V) (k : ℕ) :
    G.ParityWins p (fun n => π (n + k)) ↔ G.ParityWins p π := by
  refine exists_congr fun c => and_congr_left fun _ => ?_
  constructor
  · rintro ⟨hinf, N, hN⟩
    refine ⟨fun M => ?_, N + k, fun n hn => ?_⟩
    · rcases hinf M with ⟨n, hn, heq⟩
      exact ⟨n + k, by omega, heq⟩
    · have hsub : n - k + k = n := by omega
      simpa [hsub] using hN (n - k) (by omega)
  · rintro ⟨hinf, N, hN⟩
    refine ⟨fun M => ?_, N, fun n hn => ?_⟩
    · rcases hinf (M + k) with ⟨n, hn, heq⟩
      refine ⟨n - k, by omega, ?_⟩
      have hsub : n - k + k = n := by omega
      simpa [hsub] using heq
    · exact hN (n + k) (by omega)

/-- Build the unique play from `v₀` when player `p` follows `σ` and player `!p` follows `τ`. -/
private def jointPlay {V : Type*} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    (σ τ : V → V) (v₀ : V) : ℕ → V
  | 0 => v₀
  | n + 1 =>
      let v := jointPlay G p σ τ v₀ n
      if G.owner v = p then σ v else τ v

private theorem jointPlay_follows_left {V : Type*} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    {σ τ : V → V} (hσ : G.IsStrategy p σ) (hτ : G.IsStrategy (!p) τ) (v₀ : V) :
    G.FollowsStrategy p σ (jointPlay G p σ τ v₀) := by
  refine ⟨fun n => ?_, fun n hown => ?_⟩
  · dsimp only [jointPlay]
    split_ifs with hown
    · exact hσ _ hown
    · have hopp : G.owner (jointPlay G p σ τ v₀ n) = !p := by
        cases h1 : G.owner (jointPlay G p σ τ v₀ n) <;> cases p <;> simp_all
      exact hτ _ hopp
  · dsimp only [jointPlay]
    simp [hown]

private theorem jointPlay_follows_right {V : Type*} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    {σ τ : V → V} (hσ : G.IsStrategy p σ) (hτ : G.IsStrategy (!p) τ) (v₀ : V) :
    G.FollowsStrategy (!p) τ (jointPlay G p σ τ v₀) := by
  refine ⟨(jointPlay_follows_left G p hσ hτ v₀).1, fun n hown => ?_⟩
  dsimp only [jointPlay]
  have hne : G.owner (jointPlay G p σ τ v₀ n) ≠ p := by
    cases h1 : G.owner (jointPlay G p σ τ v₀ n) <;> cases p <;> simp_all
  simp [hne]

/-- Both players cannot simultaneously have positional winning strategies from the same vertex. -/
theorem TotalParityGame.not_both_playerWins {V : Type*} {d : ℕ} (G : TotalParityGame V d)
    (p : Bool) (v₀ : V) : ¬ (G.PlayerWins p v₀ ∧ G.PlayerWins (!p) v₀) := by
  rintro ⟨⟨σ, hσ, hwinσ⟩, ⟨τ, hτ, hwinτ⟩⟩
  let π := jointPlay G p σ τ v₀
  have h1 : G.ParityWins p π := hwinσ π rfl (jointPlay_follows_left G p hσ hτ v₀)
  have h2 : G.ParityWins (!p) π := hwinτ π rfl (jointPlay_follows_right G p hσ hτ v₀)
  exact ((G.parityWins_not_iff p π).mp h2) h1

/-- If `d = m + 1` and priority `Fin.last m` occurs infinitely often along `π`, then player
`m % 2 == 1` wins `π`. -/
private theorem parityWins_of_inf_last {V : Type*} {m : ℕ} (G : TotalParityGame V (m + 1))
    {π : ℕ → V} (hinf : OccursInfOften (fun n => G.prio (π n)) (Fin.last m)) :
    G.ParityWins (decide (m % 2 = 1)) π := by
  refine ⟨Fin.last m, ⟨hinf, 0, fun n _ => Fin.le_last _⟩, ?_⟩
  simp

/-! ### Transfinite attractors and Hartogs stabilization -/

section Transfinite

universe u

private theorem ordinal_eq_add_one_of_ne_zero_not_limit {α : Ordinal.{u}} (h0 : α ≠ 0)
    (hlim : ¬ Order.IsSuccLimit α) : ∃ β : Ordinal.{u}, α = β + 1 := by
  induction α using Ordinal.limitRecOn with
  | zero => exact absurd rfl h0
  | add_one β _ => exact ⟨β, rfl⟩
  | limit o ho _ => exact absurd ho hlim

private theorem ordinal_add_one_injective {α β : Ordinal.{u}} (h : α + 1 = β + 1) : α = β := by
  rw [← Order.succ_eq_add_one, ← Order.succ_eq_add_one] at h
  exact Order.succ_injective h

/-- Hartogs stabilization: every monotone ordinal-indexed family of subsets of `V` has a fixed
stage `F (α + 1) = F α`. -/
private theorem exists_stationary_of_monotone {V : Type u} (F : Ordinal.{u} → Set V)
    (hmono : ∀ ⦃α β : Ordinal.{u}⦄, α ≤ β → F α ⊆ F β) :
    ∃ α : Ordinal.{u}, F (α + 1) = F α := by
  by_contra hall
  push Not at hall
  let θ : Ordinal.{u} := (Order.succ (Cardinal.mk V)).ord
  have hstep : ∀ α : Ordinal.{u}, ∃ v : V, v ∈ F (α + 1) ∧ v ∉ F α := by
    intro α
    have hne := hall α
    have hsub := hmono (Order.succ_eq_add_one α ▸ Order.le_succ α)
    by_contra hnone
    push Not at hnone
    exact hne (Set.Subset.antisymm hnone hsub)
  choose f hf_in hf_not using hstep
  let g : Set.Iio θ → ULift.{u + 1} V := fun x => ULift.up (f x.1)
  have hginj : Function.Injective g := by
    intro ⟨α, hα⟩ ⟨β, hβ⟩ hEq
    have hfEq : f α = f β := ULift.up.inj hEq
    ext
    rcases lt_trichotomy α β with hlt | rfl | hgt
    · have hle : α + 1 ≤ β := Order.succ_eq_add_one α ▸ Order.succ_le_of_lt hlt
      have hmem : f α ∈ F β := hmono hle (hf_in α)
      exact absurd (hfEq ▸ hmem) (hf_not β)
    · rfl
    · have hle : β + 1 ≤ α := Order.succ_eq_add_one β ▸ Order.succ_le_of_lt hgt
      have hmem : f β ∈ F α := hmono hle (hf_in β)
      exact absurd (hfEq.symm ▸ hmem) (hf_not α)
  have hcard : Cardinal.mk (Set.Iio θ) ≤ Cardinal.mk (ULift.{u + 1} V) :=
    Cardinal.mk_le_of_injective hginj
  rw [Ordinal.cardinalMk_Iio, Cardinal.mk_uLift, Cardinal.card_ord] at hcard
  exact not_lt_of_ge (Cardinal.lift_le.mp hcard) (Order.lt_succ (Cardinal.mk V))

/-- One-step attractor operator for player `p`. -/
private def TotalParityGame.attrStep {V : Type u} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    (X : Set V) : Set V :=
  X ∪ {v | (G.owner v = p ∧ ∃ w ∈ X, G.edge v w) ∨
           (G.owner v ≠ p ∧ ∀ w, G.edge v w → w ∈ X)}

private theorem attrStep_mono {V : Type u} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    {X Y : Set V} (h : X ⊆ Y) : G.attrStep p X ⊆ G.attrStep p Y := by
  intro v hv
  rcases hv with hv | (⟨hown, w, hw, hedge⟩ | ⟨hown, hall⟩)
  · exact Or.inl (h hv)
  · exact Or.inr (Or.inl ⟨hown, w, h hw, hedge⟩)
  · exact Or.inr (Or.inr ⟨hown, fun w hw => h (hall w hw)⟩)

private theorem subset_attrStep {V : Type u} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    (X : Set V) : X ⊆ G.attrStep p X :=
  Set.subset_union_left

private theorem attrStep_empty {V : Type u} {d : ℕ} (G : TotalParityGame V d) (p : Bool) :
    G.attrStep p ∅ = ∅ := by
  ext v
  simp only [TotalParityGame.attrStep, Set.empty_union, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false, iff_false]
  rintro (⟨_, _, hw, _⟩ | ⟨_, hall⟩)
  · exact hw
  · rcases G.total v with ⟨w, hw⟩
    exact hall w hw

/-- Ordinal-indexed attractor stages starting from target set `U`. -/
private noncomputable def attrStage {V : Type u} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    (U : Set V) (α : Ordinal.{u}) : Set V :=
  Ordinal.limitRecOn α U (fun _ X => G.attrStep p X)
    (fun o _ f => ⋃ β : Set.Iio o, f β.1 β.2)

private theorem attrStage_zero {V : Type u} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    (U : Set V) : attrStage G p U 0 = U :=
  Ordinal.limitRecOn_zero ..

private theorem attrStage_add_one {V : Type u} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    (U : Set V) (α : Ordinal.{u}) :
    attrStage G p U (α + 1) = G.attrStep p (attrStage G p U α) :=
  Ordinal.limitRecOn_add_one ..

private theorem attrStage_limit {V : Type u} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    (U : Set V) {o : Ordinal.{u}} (ho : Order.IsSuccLimit o) :
    attrStage G p U o = ⋃ β : Set.Iio o, attrStage G p U β.1 :=
  Ordinal.limitRecOn_limit o _ _ _ ho

private theorem attrStage_mono {V : Type u} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    (U : Set V) : ∀ ⦃α β : Ordinal.{u}⦄, α ≤ β → attrStage G p U α ⊆ attrStage G p U β := by
  intro α β
  induction β using Ordinal.limitRecOn with
  | zero =>
    intro hle
    have hα : α = 0 := le_antisymm hle (zero_le (a := α))
    subst hα
    exact subset_rfl
  | add_one β ih =>
    intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact subset_rfl
    · have hle' : α ≤ β := Order.le_of_lt_add_one hlt
      exact (ih hle').trans (by rw [attrStage_add_one]; exact subset_attrStep ..)
  | limit o ho _ =>
    intro hle
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact subset_rfl
    · rw [attrStage_limit G p U ho]
      intro v hv
      exact Set.mem_iUnion.mpr ⟨⟨α, hlt⟩, hv⟩

/-- The `p`-attractor of `U` in `G`. -/
private def Attr {V : Type u} {d : ℕ} (G : TotalParityGame V d) (p : Bool) (U : Set V) : Set V :=
  {v | ∃ α : Ordinal.{u}, v ∈ attrStage G p U α}

private theorem subset_attr {V : Type u} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    (U : Set V) : U ⊆ Attr G p U :=
  fun _ hv => ⟨0, by rw [attrStage_zero]; exact hv⟩

private theorem attr_eq_stationary {V : Type u} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    (U : Set V) : ∃ α₀ : Ordinal.{u}, Attr G p U = attrStage G p U α₀ := by
  rcases exists_stationary_of_monotone (attrStage G p U) (attrStage_mono G p U) with ⟨α₀, hfix⟩
  have hconst : ∀ β : Ordinal.{u}, α₀ ≤ β → attrStage G p U β = attrStage G p U α₀ := by
    intro β
    induction β using Ordinal.limitRecOn with
    | zero =>
      intro hle
      have h0 : α₀ = 0 := le_antisymm hle (zero_le (a := α₀))
      subst h0; rfl
    | add_one β ih =>
      intro hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rfl
      · have hle' : α₀ ≤ β := Order.le_of_lt_add_one hlt
        rw [attrStage_add_one, ih hle', ← attrStage_add_one, hfix]
    | limit o ho ih =>
      intro hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · rfl
      · apply Set.Subset.antisymm
        · rw [attrStage_limit G p U ho]
          intro v hv
          rcases Set.mem_iUnion.mp hv with ⟨⟨β, hβo⟩, hvβ⟩
          rcases le_total α₀ β with hle' | hle'
          · exact (ih β hβo hle') ▸ hvβ
          · exact attrStage_mono G p U hle' hvβ
        · exact attrStage_mono G p U hle
  refine ⟨α₀, ?_⟩
  ext v
  constructor
  · rintro ⟨β, hvβ⟩
    rcases le_total α₀ β with hle | hle
    · exact (hconst β hle) ▸ hvβ
    · exact attrStage_mono G p U hle hvβ
  · intro hv
    exact ⟨α₀, hv⟩

private theorem attr_fixed {V : Type u} {d : ℕ} (G : TotalParityGame V d) (p : Bool) (U : Set V) :
    G.attrStep p (Attr G p U) = Attr G p U := by
  rcases attr_eq_stationary G p U with ⟨α₀, hEq⟩
  apply Set.Subset.antisymm
  · intro v hv
    rw [hEq] at hv
    exact ⟨α₀ + 1, by rw [attrStage_add_one]; exact hv⟩
  · exact subset_attrStep G p _

private theorem attr_eq_self_of_fixed {V : Type u} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    {X : Set V} (hX : G.attrStep p X = X) : Attr G p X = X := by
  apply Set.Subset.antisymm
  · rintro u ⟨γ, hu⟩
    induction γ using Ordinal.limitRecOn generalizing u with
    | zero => rw [attrStage_zero] at hu; exact hu
    | add_one γ ihγ =>
      rw [attrStage_add_one] at hu
      rw [← hX]
      exact attrStep_mono G p (fun _ hw => ihγ hw) hu
    | limit o ho ihγ =>
      rw [attrStage_limit _ _ _ ho] at hu
      rcases Set.mem_iUnion.mp hu with ⟨⟨β, hβ⟩, huβ⟩
      exact ihγ β hβ huβ
  · exact subset_attr G p X

/-- Ordinal rank of `v ∈ Attr G p U`: the least `α` with `v ∈ attrStage G p U α`. -/
private noncomputable def attrRank {V : Type u} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    (U : Set V) (v : V) : Ordinal.{u} := by
  classical
  exact if h : v ∈ Attr G p U then
    WellFoundedLT.min {α : Ordinal.{u} | v ∈ attrStage G p U α} h
  else 0

private theorem attrRank_mem {V : Type u} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    (U : Set V) {v : V} (hv : v ∈ Attr G p U) :
    v ∈ attrStage G p U (attrRank G p U v) := by
  dsimp only [attrRank]
  simp only [hv, ↓reduceDIte]
  exact WellFounded.min_mem wellFounded_lt {α : Ordinal.{u} | v ∈ attrStage G p U α} hv

private theorem attrRank_le {V : Type u} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    (U : Set V) {v : V} {α : Ordinal.{u}} (hv : v ∈ attrStage G p U α) :
    attrRank G p U v ≤ α := by
  have hmem : v ∈ Attr G p U := ⟨α, hv⟩
  dsimp only [attrRank]
  simp only [hmem, ↓reduceDIte]
  exact WellFoundedLT.min_le (s := {γ : Ordinal.{u} | v ∈ attrStage G p U γ}) hv

private theorem attrRank_eq_succ_of_notMem {V : Type u} {d : ℕ} (G : TotalParityGame V d)
    (p : Bool) (U : Set V) {v : V} (hv : v ∈ Attr G p U) (hnot : v ∉ U) :
    ∃ β : Ordinal.{u}, attrRank G p U v = β + 1 ∧ v ∉ attrStage G p U β := by
  let α := attrRank G p U v
  have hvα : v ∈ attrStage G p U α := attrRank_mem G p U hv
  have hne0 : α ≠ 0 := by
    intro h0
    rw [h0, attrStage_zero] at hvα
    exact hnot hvα
  have hnotlim : ¬ Order.IsSuccLimit α := by
    intro hlim
    rw [attrStage_limit G p U hlim] at hvα
    rcases Set.mem_iUnion.mp hvα with ⟨⟨β, hβα⟩, hvβ⟩
    exact not_lt_of_ge (attrRank_le G p U hvβ) hβα
  rcases ordinal_eq_add_one_of_ne_zero_not_limit hne0 hnotlim with ⟨β, hβ⟩
  refine ⟨β, hβ, ?_⟩
  intro hvβ
  have hle : α ≤ β := attrRank_le G p U hvβ
  rw [hβ] at hle
  exact not_lt_of_ge hle (Order.lt_add_one_iff.mpr le_rfl)

/-- Existence of a positional attractor strategy strictly decreasing `attrRank` outside `U`. -/
private theorem exists_attr_strategy {V : Type u} {d : ℕ} (G : TotalParityGame V d) (p : Bool)
    (U : Set V) :
    ∃ σ : V → V,
      G.IsStrategy p σ ∧
      ∀ v ∈ Attr G p U, v ∉ U →
        (G.owner v = p → σ v ∈ Attr G p U ∧ attrRank G p U (σ v) < attrRank G p U v) ∧
        (G.owner v ≠ p → ∀ w, G.edge v w →
          w ∈ Attr G p U ∧ attrRank G p U w < attrRank G p U v) := by
  classical
  have hstep : ∀ v : V, ∃ w : V, G.edge v w ∧
      (v ∈ Attr G p U → v ∉ U → G.owner v = p →
        w ∈ Attr G p U ∧ attrRank G p U w < attrRank G p U v) := by
    intro v
    by_cases hcond : v ∈ Attr G p U ∧ v ∉ U ∧ G.owner v = p
    · rcases hcond with ⟨hv, hnot, hown⟩
      rcases attrRank_eq_succ_of_notMem G p U hv hnot with ⟨β, hβ, hvβ⟩
      have hv1 : v ∈ G.attrStep p (attrStage G p U β) := by
        rw [← attrStage_add_one, ← hβ]
        exact attrRank_mem G p U hv
      rcases hv1 with hv0 | (⟨_, w, hw, hedge⟩ | ⟨hne, _⟩)
      · exact absurd hv0 hvβ
      · refine ⟨w, hedge, fun _ _ _ => ⟨⟨β, hw⟩, ?_⟩⟩
        rw [hβ]
        exact Order.lt_add_one_iff.mpr (attrRank_le G p U hw)
      · exact absurd hown hne
    · rcases G.total v with ⟨w, hw⟩
      exact ⟨w, hw, fun hv hnot hown => absurd ⟨hv, hnot, hown⟩ hcond⟩
  choose σ hσ_edge hσ_dec using hstep
  refine ⟨σ, fun v _ => hσ_edge v, fun v hv hnot => ⟨hσ_dec v hv hnot, fun hne w hedge => ?_⟩⟩
  rcases attrRank_eq_succ_of_notMem G p U hv hnot with ⟨β, hβ, hvβ⟩
  have hv1 : v ∈ G.attrStep p (attrStage G p U β) := by
    rw [← attrStage_add_one, ← hβ]
    exact attrRank_mem G p U hv
  rcases hv1 with hv0 | (⟨hown, _⟩ | ⟨_, hall⟩)
  · exact absurd hv0 hvβ
  · exact absurd hown hne
  · have hw := hall w hedge
    refine ⟨⟨β, hw⟩, ?_⟩
    rw [hβ]
    exact Order.lt_add_one_iff.mpr (attrRank_le G p U hw)

/-- Induced total subgame on `V \ X` whenever `X` is `opp`-attractor closed. -/
private def restrictCompl {V : Type u} {d : ℕ} (G : TotalParityGame V d) {opp : Bool}
    (X : Set V) (hX : G.attrStep opp X = X) : TotalParityGame {v : V // v ∉ X} d where
  owner v := G.owner v.1
  edge v w := G.edge v.1 w.1
  prio v := G.prio v.1
  total v := by
    by_cases hown : G.owner v.1 = opp
    · rcases G.total v.1 with ⟨w, hw⟩
      have hwX : w ∉ X := by
        intro hwX
        have hvX : v.1 ∈ G.attrStep opp X := Or.inr (Or.inl ⟨hown, w, hwX, hw⟩)
        rw [hX] at hvX
        exact v.2 hvX
      exact ⟨⟨w, hwX⟩, hw⟩
    · by_contra hnone
      push Not at hnone
      have hvX : v.1 ∈ G.attrStep opp X := Or.inr (Or.inr ⟨hown, fun w hw => by
        by_contra hwX
        exact hnone ⟨w, hwX⟩ hw⟩)
      rw [hX] at hvX
      exact v.2 hvX

/-- In `G`, if `X` is `opp`-attractor closed, no `opp`-vertex outside `X` has an edge into `X`. -/
private theorem not_mem_of_edge_of_attr_closed {V : Type u} {d : ℕ} (G : TotalParityGame V d)
    {opp : Bool} {X : Set V} (hX : G.attrStep opp X = X) {v w : V}
    (hv : v ∉ X) (hown : G.owner v = opp) (hedge : G.edge v w) : w ∉ X := by
  intro hwX
  have hvX : v ∈ G.attrStep opp X := Or.inr (Or.inl ⟨hown, w, hwX, hedge⟩)
  rw [hX] at hvX
  exact hv hvX

/-- Restrict priorities from `Fin (m + 1)` to `Fin m` when all vertices have priority `< m`. -/
private def castPrioGame {V : Type u} {m : ℕ} (G : TotalParityGame V (m + 1))
    (hlt : ∀ v, (G.prio v).val < m) : TotalParityGame V m where
  owner := G.owner
  edge := G.edge
  prio v := ⟨(G.prio v).val, hlt v⟩
  total := G.total

private theorem parityWins_castPrioGame_iff {V : Type u} {m : ℕ} (G : TotalParityGame V (m + 1))
    (hlt : ∀ v, (G.prio v).val < m) (p : Bool) (π : ℕ → V) :
    (castPrioGame G hlt).ParityWins p π ↔ G.ParityWins p π := by
  constructor
  · rintro ⟨c, ⟨hinf, N, hN⟩, hpar⟩
    refine ⟨⟨c.val, lt_trans c.isLt (Nat.lt_succ_self m)⟩, ⟨?_, N, ?_⟩, hpar⟩
    · intro M
      rcases hinf M with ⟨n, hn, heq⟩
      have hval : (G.prio (π n)).val = c.val := congrArg Fin.val heq
      exact ⟨n, hn, Fin.ext hval⟩
    · intro n hn
      exact Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp (hN n hn))
  · rintro ⟨c, ⟨hinf, N, hN⟩, hpar⟩
    rcases hinf 0 with ⟨n₀, _, hn₀⟩
    dsimp only at hn₀
    have hc_lt : c.val < m := by
      have := hlt (π n₀)
      rw [hn₀] at this
      exact this
    refine ⟨⟨c.val, hc_lt⟩, ⟨?_, N, ?_⟩, hpar⟩
    · intro M
      rcases hinf M with ⟨n, hn, heq⟩
      have hval : ((castPrioGame G hlt).prio (π n)).val = c.val := congrArg Fin.val heq
      exact ⟨n, hn, Fin.ext hval⟩
    · intro n hn
      exact Fin.mk_le_mk.mpr (Fin.mk_le_mk.mp (hN n hn))

/-! ### Positional determinacy of arbitrary parity games (Zielonka 1998) -/

/-- A winning region is invariant under a winning strategy against arbitrary opponent moves. -/
private theorem winsFrom_step_mem {V : Type u} {d : ℕ} (G : TotalParityGame V d) {p : Bool}
    {W : Set V} {σ τ : V → V}
    (hW : ∀ v ∈ W, G.WinsFrom p σ v) (hWc : ∀ v ∉ W, G.WinsFrom (!p) τ v)
    {v w : V} (hv : v ∈ W) (hedge : G.edge v w) (hmove : G.owner v = p → w = σ v) :
    w ∈ W := by
  by_contra hw
  have hσ := (hW v hv).1
  have hσ' : G.IsStrategy (!(!p)) σ := (Bool.not_not p).symm ▸ hσ
  have hτ := (hWc w hw).1
  let π₀ := jointPlay G (!p) τ σ w
  let π : ℕ → V := fun n => match n with | 0 => v | k + 1 => π₀ k
  have hfolσ : G.FollowsStrategy p σ π := by
    refine ⟨fun n => ?_, fun n hown => ?_⟩
    · cases n with
      | zero => exact hedge
      | succ k => exact (jointPlay_follows_right G (!p) hτ hσ' w).1 k
    · cases n with
      | zero => exact hmove hown
      | succ k =>
        have hown' : G.owner (π₀ k) = !(!p) := by simpa using hown
        exact (jointPlay_follows_right G (!p) hτ hσ' w).2 k hown'
  have hwin1 : G.ParityWins p π := (hW v hv).2 π rfl hfolσ
  have hwin1' : G.ParityWins p π₀ := (G.parityWins_shift p π 1).mpr hwin1
  have hwin2 : G.ParityWins (!p) π₀ :=
    (hWc w hw).2 π₀ rfl (jointPlay_follows_left G (!p) hτ hσ' w)
  exact ((G.parityWins_not_iff p π₀).mp hwin2) hwin1'

/-- Any non-increasing sequence of ordinals eventually stabilizes. -/
private theorem exists_const_of_antitone_ordinal {f : ℕ → Ordinal.{u}}
    (hanti : ∀ n, f (n + 1) ≤ f n) : ∃ N : ℕ, ∀ n ≥ N, f n = f N := by
  have hne : (Set.range f).Nonempty := ⟨f 0, 0, rfl⟩
  rcases WellFounded.min_mem wellFounded_lt (Set.range f) hne with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hle : f n ≤ f N := by
    have hdiff : n = N + (n - N) := by omega
    rw [hdiff]
    generalize n - N = k
    induction k with
    | zero => simp
    | succ k ih => exact le_trans (hanti (N + k)) ih
  have hge : f N ≤ f n := by
    rw [hN]
    exact WellFoundedLT.min_le (s := Set.range f) ⟨n, rfl⟩
  exact le_antisymm hle hge

/-- Non-dependent packaging of one recursive Zielonka stage on `V \ X` (where `X` is
`opp`-attractor closed). Lifting the subgame winning region and strategies back to plain `Set V`
and `V → V` eliminates dependent subtype transport across ordinals. -/
private theorem exists_stage_data {V : Type u} {m : ℕ} (G : TotalParityGame V (m + 1))
    (ih : ∀ {W : Type u} (H : TotalParityGame W m),
      ∃ (W₀ : Set W) (σ₀ σ₁ : W → W),
        (∀ v ∈ W₀, H.WinsFrom false σ₀ v) ∧ (∀ v ∉ W₀, H.WinsFrom true σ₁ v))
    (X : Set V) (hX : G.attrStep (!decide (m % 2 = 1)) X = X) :
    let p : Bool := decide (m % 2 = 1)
    let opp : Bool := !p
    ∃ (Wopp : Set V) (σopp : V → V),
      (∀ v ∈ Wopp, v ∉ X) ∧
      G.IsStrategy opp σopp ∧
      (∀ v ∈ Wopp, G.owner v = opp → σopp v ∈ Wopp) ∧
      (∀ v ∈ Wopp, G.owner v ≠ opp → ∀ w ∉ X, G.edge v w → w ∈ Wopp) ∧
      (∀ v ∈ Wopp, ∀ π, π 0 = v → (∀ n, π n ∈ Wopp) →
        G.FollowsStrategy opp σopp π → G.ParityWins opp π) ∧
      (Wopp = ∅ → ∃ σp_all : V → V, ∀ v ∉ X, G.WinsFrom p σp_all v) := by
  classical
  intro p opp
  have hopp_not : (!opp) = p := Bool.not_not p
  let GX := restrictCompl G X hX
  let Vtop : Set {v : V // v ∉ X} := {v | GX.prio v = Fin.last m}
  let A := Attr GX p Vtop
  let hA := attr_fixed GX p Vtop
  let Gsub := restrictCompl GX A hA
  have hlt : ∀ v : {v : {v : V // v ∉ X} // v ∉ A}, (Gsub.prio v).val < m := by
    intro v
    have hne : GX.prio v.1 ≠ Fin.last m := fun htop => v.2 (subset_attr GX p Vtop htop)
    exact lt_of_le_of_ne (Fin.le_last _) (fun hval => hne (Fin.ext hval))
  let H := castPrioGame Gsub hlt
  have hH : ∃ (Wsub : Set {v : {v : V // v ∉ X} // v ∉ A})
      (σopp_s σp_s : {v : {v : V // v ∉ X} // v ∉ A} → _),
      (∀ v ∈ Wsub, H.WinsFrom opp σopp_s v) ∧ (∀ v ∉ Wsub, H.WinsFrom p σp_s v) := by
    rcases ih H with ⟨W₀, σ₀, σ₁, h0, h1⟩
    cases hp : p with
    | false =>
      have hopp : opp = true := by simp [opp, hp]
      refine ⟨W₀ᶜ, σ₁, σ₀, ?_, ?_⟩
      · intro v hv; simpa [hopp] using h1 v hv
      · intro v hv; simpa [hp] using h0 v (not_not.mp hv)
    | true =>
      have hopp : opp = false := by simp [opp, hp]
      refine ⟨W₀, σ₀, σ₁, ?_, ?_⟩
      · intro v hv; simpa [hopp] using h0 v hv
      · intro v hv; simpa [hp] using h1 v hv
  rcases hH with ⟨Wsub, σopp_s, σp_s, hWsub_opp, hWsub_p⟩
  let Wopp : Set V := {v : V | ∃ (hv : v ∉ X) (hvA : ⟨v, hv⟩ ∉ A), ⟨⟨v, hv⟩, hvA⟩ ∈ Wsub}
  let σopp : V → V := fun v =>
    if hv : v ∈ Wopp then (σopp_s ⟨⟨v, hv.1⟩, hv.2.choose⟩).1.1
    else (G.total v).choose
  have hWsub_p' : ∀ v ∉ Wsub, H.WinsFrom (!opp) σp_s v := by
    intro v hv; simpa [hopp_not] using hWsub_p v hv
  refine ⟨Wopp, σopp, fun _ hv => hv.1, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hown
    dsimp only [σopp]
    by_cases hv : v ∈ Wopp
    · simp only [hv, ↓reduceDIte]
      exact (hWsub_opp _ hv.2.choose_spec).1 ⟨⟨v, hv.1⟩, hv.2.choose⟩ hown
    · simp only [hv, ↓reduceDIte]
      exact (G.total v).choose_spec
  · intro v hv hown
    dsimp only [σopp]
    simp only [hv, ↓reduceDIte]
    have hnext := winsFrom_step_mem H hWsub_opp hWsub_p' hv.2.choose_spec
      ((hWsub_opp _ hv.2.choose_spec).1 ⟨⟨v, hv.1⟩, hv.2.choose⟩ hown) (fun _ => rfl)
    exact ⟨(σopp_s ⟨⟨v, hv.1⟩, hv.2.choose⟩).1.2, (σopp_s ⟨⟨v, hv.1⟩, hv.2.choose⟩).2, hnext⟩
  · intro v hv hne w hwX hedge
    have hp_own : G.owner v = p := by cases h1 : G.owner v <;> cases hp : p <;> simp_all [opp]
    have hwA : (⟨w, hwX⟩ : {u : V // u ∉ X}) ∉ A := by
      intro hwA
      have hv_inA : (⟨v, hv.1⟩ : {u : V // u ∉ X}) ∈ GX.attrStep p A :=
        Or.inr (Or.inl ⟨hp_own, ⟨w, hwX⟩, hwA, hedge⟩)
      rw [hA] at hv_inA
      exact hv.2.choose hv_inA
    have hwW := winsFrom_step_mem H hWsub_opp hWsub_p' hv.2.choose_spec
      (w := ⟨⟨w, hwX⟩, hwA⟩) hedge (fun h => absurd h hne)
    exact ⟨hwX, hwA, hwW⟩
  · intro v hv π hπ0 hstay hfol
    let π' : ℕ → {v : {v : V // v ∉ X} // v ∉ A} :=
      fun n => ⟨⟨π n, (hstay n).1⟩, (hstay n).2.choose⟩
    have hfol' : H.FollowsStrategy opp σopp_s π' := by
      refine ⟨fun n => hfol.1 n, fun n hown => ?_⟩
      have hm := hfol.2 n hown
      dsimp only [σopp] at hm
      simp only [hstay n, ↓reduceDIte] at hm
      exact Subtype.ext (Subtype.ext hm)
    have hwin' : H.ParityWins opp π' :=
      (hWsub_opp (π' 0) (hstay 0).2.choose_spec).2 π' rfl hfol'
    exact (parityWins_castPrioGame_iff Gsub hlt opp π').mp hwin'
  · intro hWopp_emp
    have hWsub_emp : ∀ u, u ∉ Wsub := by
      intro ⟨⟨v, hv⟩, hvA⟩ hvmem
      have : v ∈ Wopp := ⟨hv, hvA, hvmem⟩
      rw [hWopp_emp] at this
      exact this
    rcases exists_attr_strategy GX p Vtop with ⟨σA, hσA_strat, hσA_dec⟩
    let σp_all : V → V := fun v =>
      if hv : v ∉ X then
        if hvA : ⟨v, hv⟩ ∈ A then
          if ⟨v, hv⟩ ∈ Vtop then (GX.total ⟨v, hv⟩).choose.1
          else (σA ⟨v, hv⟩).1
        else (σp_s ⟨⟨v, hv⟩, hvA⟩).1.1
      else (G.total v).choose
    refine ⟨σp_all, fun v₀ hv₀ => ⟨?_, fun π hπ0 hfol => ?_⟩⟩
    · intro v hown
      dsimp only [σp_all]
      by_cases hv : v ∉ X
      · simp only [hv]
        by_cases hvA : (⟨v, hv⟩ : {u : V // u ∉ X}) ∈ A
        · simp only [hvA, ↓reduceDIte]
          by_cases hvtop : (⟨v, hv⟩ : {u : V // u ∉ X}) ∈ Vtop
          · simp only [hvtop, ↓reduceIte]
            exact (GX.total ⟨v, hv⟩).choose_spec
          · simp only [hvtop, ↓reduceIte]
            exact hσA_strat ⟨v, hv⟩ hown
        · simp only [hvA, ↓reduceDIte]
          exact (hWsub_p ⟨⟨v, hv⟩, hvA⟩ (hWsub_emp _)).1 ⟨⟨v, hv⟩, hvA⟩ hown
      · simp only [hv]
        exact (G.total v).choose_spec
    · have hstay : ∀ n, π n ∉ X := by
        intro n
        induction n with
        | zero => exact hπ0 ▸ hv₀
        | succ n ihn =>
          by_cases hown : G.owner (π n) = p
          · rw [hfol.2 n hown]
            dsimp only [σp_all]
            simp only [ihn]
            by_cases hvA : (⟨π n, ihn⟩ : {u : V // u ∉ X}) ∈ A
            · simp only [hvA, ↓reduceDIte]
              by_cases hvtop : (⟨π n, ihn⟩ : {u : V // u ∉ X}) ∈ Vtop
              · simp only [hvtop, ↓reduceIte]; exact (GX.total ⟨π n, ihn⟩).choose.2
              · simp only [hvtop, ↓reduceIte]; exact (σA ⟨π n, ihn⟩).2
            · simp only [hvA, ↓reduceDIte]
              exact (σp_s ⟨⟨π n, ihn⟩, hvA⟩).1.2
          · have hopp_own : G.owner (π n) = opp := by
              cases h1 : G.owner (π n) <;> cases hp : p <;> simp_all [opp]
            exact not_mem_of_edge_of_attr_closed G hX ihn hopp_own (hfol.1 n)
      by_cases hinfA : ∀ N, ∃ n ≥ N, (⟨π n, hstay n⟩ : {u : V // u ∉ X}) ∈ A
      · have hinfTop : OccursInfOften (fun n => G.prio (π n)) (Fin.last m) := by
          intro N
          rcases hinfA N with ⟨n₀, hn₀, hA_n₀⟩
          have hhit : ∃ k, (⟨π (n₀ + k), hstay (n₀ + k)⟩ : {u : V // u ∉ X}) ∈ Vtop := by
            by_contra hno
            push Not at hno
            have hinA : ∀ k, (⟨π (n₀ + k), hstay (n₀ + k)⟩ : {u : V // u ∉ X}) ∈ A ∧
                (k = 0 ∨ attrRank GX p Vtop ⟨π (n₀ + k), hstay (n₀ + k)⟩ <
                  attrRank GX p Vtop ⟨π (n₀ + (k - 1)), hstay (n₀ + (k - 1))⟩) := by
              intro k
              induction k with
              | zero => exact ⟨hA_n₀, Or.inl rfl⟩
              | succ k ihk =>
                have hkA := ihk.1
                have hknot := hno k
                have hdec := hσA_dec ⟨π (n₀ + k), hstay (n₀ + k)⟩ hkA hknot
                have hedge : GX.edge ⟨π (n₀ + k), hstay (n₀ + k)⟩
                    ⟨π (n₀ + (k + 1)), hstay (n₀ + (k + 1))⟩ := hfol.1 (n₀ + k)
                by_cases hown : G.owner (π (n₀ + k)) = p
                · have hnext : π (n₀ + (k + 1)) = (σA ⟨π (n₀ + k), hstay (n₀ + k)⟩).1 := by
                    have hm := hfol.2 (n₀ + k) hown
                    dsimp only [σp_all] at hm
                    simp only [hstay (n₀ + k), ↓reduceDIte, hkA, hknot, ↓reduceIte] at hm
                    exact hm
                  have hsubEq : (⟨π (n₀ + (k + 1)), hstay (n₀ + (k + 1))⟩ : {u : V // u ∉ X}) =
                      σA ⟨π (n₀ + k), hstay (n₀ + k)⟩ := Subtype.ext hnext
                  rw [hsubEq]
                  exact ⟨(hdec.1 hown).1, Or.inr (by simpa using (hdec.1 hown).2)⟩
                · exact ⟨(hdec.2 hown _ hedge).1, Or.inr (by simpa using (hdec.2 hown _ hedge).2)⟩
            have hanti : ∀ k,
                attrRank GX p Vtop ⟨π (n₀ + (k + 1)), hstay (n₀ + (k + 1))⟩ <
                attrRank GX p Vtop ⟨π (n₀ + k), hstay (n₀ + k)⟩ := by
              intro k
              rcases (hinA (k + 1)).2 with h0 | hlt
              · cases h0
              · simpa using hlt
            rcases exists_const_of_antitone_ordinal (fun k => le_of_lt (hanti k)) with ⟨K, hK⟩
            exact ne_of_lt (hanti K) (hK (K + 1) (Nat.le_succ K))
          rcases hhit with ⟨k, hk⟩
          exact ⟨n₀ + k, by omega, hk⟩
        exact parityWins_of_inf_last G hinfTop
      · push Not at hinfA
        rcases hinfA with ⟨N, hN⟩
        let π' : ℕ → {v : {v : V // v ∉ X} // v ∉ A} :=
          fun k => ⟨⟨π (k + N), hstay (k + N)⟩, hN (k + N) (by omega)⟩
        have hfol' : H.FollowsStrategy p σp_s π' := by
          refine ⟨fun k => ?_, fun k hown => ?_⟩
          · have := hfol.1 (k + N)
            rwa [show k + N + 1 = k + 1 + N by omega] at this
          · have hm := hfol.2 (k + N) hown
            rw [show k + N + 1 = k + 1 + N by omega] at hm
            dsimp only [σp_all] at hm
            have hnotA := hN (k + N) (by omega)
            simp only [hstay (k + N), ↓reduceDIte, hnotA] at hm
            exact Subtype.ext (Subtype.ext hm)
        have hwin' : H.ParityWins p π' :=
          (hWsub_p (π' 0) (hWsub_emp _)).2 π' rfl hfol'
        have hwinG : G.ParityWins p (fun k => π (k + N)) :=
          (parityWins_castPrioGame_iff Gsub hlt p π').mp hwin'
        exact (G.parityWins_shift p π N).mp hwinG

/-- **Positional Determinacy of Parity Games** (Emerson–Jutla 1991, Mostowski 1991,
Zielonka 1998): in every total parity game on an arbitrary vertex set `V` with priorities in
`Fin d`, the vertices partition into `W₀` (won by Eve with a single positional strategy `σ₀`)
and `W₀ᶜ` (won by Adam with a single positional strategy `σ₁`). -/
theorem TotalParityGame.positional_determinacy (d : ℕ) :
    ∀ {V : Type u} (G : TotalParityGame V d),
      ∃ (W₀ : Set V) (σ₀ σ₁ : V → V),
        (∀ v ∈ W₀, G.WinsFrom false σ₀ v) ∧ (∀ v ∉ W₀, G.WinsFrom true σ₁ v) := by
  induction d with
  | zero =>
    intro V G
    exact ⟨∅, id, id, fun _ h => False.elim h, fun v _ => Fin.elim0 (G.prio v)⟩
  | succ m ih =>
    intro V G
    classical
    let p : Bool := decide (m % 2 = 1)
    let opp : Bool := !p
    -- Non-dependent stage choice on `Attr G opp X` for arbitrary `X : Set V`.
    let stageEx (X : Set V) := exists_stage_data G ih (Attr G opp X) (attr_fixed G opp X)
    let stageW (X : Set V) : Set V := (stageEx X).choose
    let stageσ (X : Set V) : V → V := (stageEx X).choose_spec.choose
    have hstage_disj : ∀ X v, v ∈ stageW X → v ∉ Attr G opp X :=
      fun X => (stageEx X).choose_spec.choose_spec.1
    have hstage_strat : ∀ X, G.IsStrategy opp (stageσ X) :=
      fun X => (stageEx X).choose_spec.choose_spec.2.1
    have hstage_stay : ∀ X v, v ∈ stageW X → G.owner v = opp → stageσ X v ∈ stageW X :=
      fun X => (stageEx X).choose_spec.choose_spec.2.2.1
    have hstage_trap : ∀ X v, v ∈ stageW X → G.owner v ≠ opp →
        ∀ w, w ∉ Attr G opp X → G.edge v w → w ∈ stageW X :=
      fun X => (stageEx X).choose_spec.choose_spec.2.2.2.1
    have hstage_win : ∀ X v, v ∈ stageW X → ∀ π, π 0 = v → (∀ n, π n ∈ stageW X) →
        G.FollowsStrategy opp (stageσ X) π → G.ParityWins opp π :=
      fun X => (stageEx X).choose_spec.choose_spec.2.2.2.2.1
    have hstage_emp : ∀ X, stageW X = ∅ → ∃ σp_all, ∀ v ∉ Attr G opp X, G.WinsFrom p σp_all v :=
      fun X => (stageEx X).choose_spec.choose_spec.2.2.2.2.2
    -- Transfinite chain `chain : Ordinal.{u} → Set V`.
    let chain : Ordinal.{u} → Set V := fun α =>
      Ordinal.limitRecOn α ∅ (fun _ X => Attr G opp (Attr G opp X ∪ stageW X))
        (fun o _ f => Attr G opp (⋃ β : Set.Iio o, f β.1 β.2))
    have hchain_zero : chain 0 = ∅ := Ordinal.limitRecOn_zero ..
    have hchain_succ : ∀ α, chain (α + 1) = Attr G opp (Attr G opp (chain α) ∪ stageW (chain α)) :=
      fun α => Ordinal.limitRecOn_add_one ..
    have hchain_lim : ∀ o, Order.IsSuccLimit o →
        chain o = Attr G opp (⋃ β : Set.Iio o, chain β.1) :=
      fun o ho => Ordinal.limitRecOn_limit o _ _ _ ho
    have hchain_closed : ∀ α, G.attrStep opp (chain α) = chain α := by
      intro α
      induction α using Ordinal.limitRecOn with
      | zero => rw [hchain_zero]; exact attrStep_empty G opp
      | add_one α _ => rw [hchain_succ]; exact attr_fixed G opp _
      | limit o ho _ => rw [hchain_lim o ho]; exact attr_fixed G opp _
    have hAttr_chain : ∀ α, Attr G opp (chain α) = chain α :=
      fun α => attr_eq_self_of_fixed G opp (hchain_closed α)
    have hsucc_eq : ∀ α, chain (α + 1) = Attr G opp (chain α ∪ stageW (chain α)) :=
      fun α => by rw [hchain_succ, hAttr_chain α]
    have hchain_mono : ∀ ⦃α β : Ordinal.{u}⦄, α ≤ β → chain α ⊆ chain β := by
      intro α β
      induction β using Ordinal.limitRecOn with
      | zero =>
        intro hle
        have h0 : α = 0 := le_antisymm hle (zero_le (a := α))
        subst h0; exact subset_rfl
      | add_one β ih =>
        intro hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact subset_rfl
        · have hle' : α ≤ β := Order.le_of_lt_add_one hlt
          refine (ih hle').trans ?_
          rw [hsucc_eq β]
          exact Set.subset_union_left.trans (subset_attr G opp _)
      | limit o ho _ =>
        intro hle
        rcases eq_or_lt_of_le hle with rfl | hlt
        · exact subset_rfl
        · rw [hchain_lim o ho]
          intro v hv
          exact subset_attr G opp _ (Set.mem_iUnion.mpr ⟨⟨α, hlt⟩, hv⟩)
    -- Find stationary stage `α₀` with `chain (α₀ + 1) = chain α₀`.
    rcases exists_stationary_of_monotone chain hchain_mono with ⟨α₀, hfix⟩
    let X₀ : Set V := chain α₀
    -- Part 1: `stageW X₀ = ∅`, so `p` wins on `V \ X₀`.
    have hW₀_empty : stageW X₀ = ∅ := by
      ext v
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hvW
      have hv1 : v ∈ chain (α₀ + 1) := by
        rw [hsucc_eq α₀]
        exact subset_attr G opp _ (Or.inr hvW)
      rw [hfix] at hv1
      exact hstage_disj X₀ v hvW (by rw [hAttr_chain α₀]; exact hv1)
    rcases hstage_emp X₀ hW₀_empty with ⟨σp_all, hσp_all_wins'⟩
    have hσp_all_wins : ∀ v ∉ X₀, G.WinsFrom p σp_all v := by
      intro v hv
      exact hσp_all_wins' v (by rw [hAttr_chain α₀]; exact hv)
    -- Part 2: `opp` wins on `X₀ = chain α₀`.
    have hStratSucc : ∀ α, ∃ σ : V → V,
        G.IsStrategy opp σ ∧
        ∀ v ∈ chain (α + 1), v ∉ chain α ∪ stageW (chain α) →
          (G.owner v = opp → σ v ∈ chain (α + 1) ∧
            attrRank G opp (chain α ∪ stageW (chain α)) (σ v) <
              attrRank G opp (chain α ∪ stageW (chain α)) v) ∧
          (G.owner v ≠ opp → ∀ w, G.edge v w →
            w ∈ chain (α + 1) ∧
            attrRank G opp (chain α ∪ stageW (chain α)) w <
              attrRank G opp (chain α ∪ stageW (chain α)) v) := by
      intro α
      simpa only [← hsucc_eq α] using exists_attr_strategy G opp (chain α ∪ stageW (chain α))
    choose σSucc hσSucc_strat hσSucc_dec using hStratSucc
    have hStratLim : ∀ o, Order.IsSuccLimit o → ∃ σ : V → V,
        G.IsStrategy opp σ ∧
        ∀ v ∈ chain o, v ∉ (⋃ β : Set.Iio o, chain β.1) →
          (G.owner v = opp → σ v ∈ chain o ∧
            attrRank G opp (⋃ β : Set.Iio o, chain β.1) (σ v) <
              attrRank G opp (⋃ β : Set.Iio o, chain β.1) v) ∧
          (G.owner v ≠ opp → ∀ w, G.edge v w →
            w ∈ chain o ∧
            attrRank G opp (⋃ β : Set.Iio o, chain β.1) w <
              attrRank G opp (⋃ β : Set.Iio o, chain β.1) v) := by
      intro o ho
      simpa only [← hchain_lim o ho] using
        exists_attr_strategy G opp (⋃ β : Set.Iio o, chain β.1)
    let σLim (o : Ordinal.{u}) : V → V :=
      if ho : Order.IsSuccLimit o then (hStratLim o ho).choose else id
    have hσLim_strat : ∀ o, Order.IsSuccLimit o → G.IsStrategy opp (σLim o) := by
      intro o ho
      dsimp only [σLim]
      simp only [ho, ↓reduceDIte]
      exact (hStratLim o ho).choose_spec.1
    have hσLim_dec : ∀ o, Order.IsSuccLimit o →
        ∀ v ∈ chain o, v ∉ (⋃ β : Set.Iio o, chain β.1) →
          (G.owner v = opp → σLim o v ∈ chain o ∧
            attrRank G opp (⋃ β : Set.Iio o, chain β.1) (σLim o v) <
              attrRank G opp (⋃ β : Set.Iio o, chain β.1) v) ∧
          (G.owner v ≠ opp → ∀ w, G.edge v w →
            w ∈ chain o ∧
            attrRank G opp (⋃ β : Set.Iio o, chain β.1) w <
              attrRank G opp (⋃ β : Set.Iio o, chain β.1) v) := by
      intro o ho
      dsimp only [σLim]
      simp only [ho, ↓reduceDIte]
      exact (hStratLim o ho).choose_spec.2
    let st (v : V) : Ordinal.{u} :=
      if h : ∃ α : Ordinal.{u}, v ∈ chain α then
        WellFoundedLT.min {α : Ordinal.{u} | v ∈ chain α} h
      else 0
    have hst_mem : ∀ {v : V} (hv : ∃ α, v ∈ chain α), v ∈ chain (st v) := by
      intro v hv
      simp only [st, hv, ↓reduceDIte]
      exact WellFounded.min_mem wellFounded_lt {α : Ordinal.{u} | v ∈ chain α} hv
    have hst_le : ∀ {v : V} {α : Ordinal.{u}}, v ∈ chain α → st v ≤ α := by
      intro v α hv
      have hex : ∃ γ, v ∈ chain γ := ⟨α, hv⟩
      simp only [st, hex, ↓reduceDIte]
      exact WellFoundedLT.min_le (s := {γ : Ordinal.{u} | v ∈ chain γ}) hv
    have hst_ne_zero : ∀ {v : V}, (∃ α, v ∈ chain α) → st v ≠ 0 := by
      intro v hv h0
      have := hst_mem hv
      rw [h0, hchain_zero] at this
      exact this
    let predSt (v : V) : Ordinal.{u} :=
      if hv : ∃ α, v ∈ chain α then
        if hlim : Order.IsSuccLimit (st v) then 0
        else (ordinal_eq_add_one_of_ne_zero_not_limit (hst_ne_zero hv) hlim).choose
      else 0
    have hpredSt_spec : ∀ {v : V} (hv : ∃ α, v ∈ chain α), ¬ Order.IsSuccLimit (st v) →
        st v = predSt v + 1 := by
      intro v hv hlim
      dsimp only [predSt]
      simp only [hv, ↓reduceDIte, hlim]
      exact (ordinal_eq_add_one_of_ne_zero_not_limit (hst_ne_zero hv) hlim).choose_spec
    have hpredSt_eq : ∀ {v : V} {α : Ordinal.{u}} (hv : ∃ β, v ∈ chain β),
        ¬ Order.IsSuccLimit (st v) → st v = α + 1 → predSt v = α := by
      intro v α hv hlim hst
      have hspec := hpredSt_spec hv hlim
      rw [hst] at hspec
      exact ordinal_add_one_injective hspec.symm
    let σopp_all : V → V := fun v =>
      if hv : ∃ α, v ∈ chain α then
        if Order.IsSuccLimit (st v) then
          σLim (st v) v
        else
          let α := predSt v
          if v ∈ stageW (chain α) then stageσ (chain α) v else σSucc α v
      else (G.total v).choose
    have hσopp_all_strat : G.IsStrategy opp σopp_all := by
      intro v hown
      dsimp only [σopp_all]
      by_cases hv : ∃ α, v ∈ chain α
      · simp only [hv, ↓reduceDIte]
        by_cases hlim : Order.IsSuccLimit (st v)
        · simp only [hlim, ↓reduceIte]
          exact hσLim_strat (st v) hlim v hown
        · simp only [hlim, ↓reduceIte]
          by_cases hvW : v ∈ stageW (chain (predSt v))
          · simp only [hvW, ↓reduceIte]; exact hstage_strat _ v hown
          · simp only [hvW, ↓reduceIte]; exact hσSucc_strat _ v hown
      · simp only [hv, ↓reduceDIte]
        exact (G.total v).choose_spec
    have hσopp_step_le : ∀ v, (∃ α, v ∈ chain α) → ∀ w, G.edge v w →
        (G.owner v = opp → w = σopp_all v) →
        (∃ α, w ∈ chain α) ∧ st w ≤ st v := by
      intro v hv w hedge hmove
      have hv_in : v ∈ chain (st v) := hst_mem hv
      by_cases hlim : Order.IsSuccLimit (st v)
      · have hvnot : v ∉ (⋃ β : Set.Iio (st v), chain β.1) := by
          intro hmem
          rcases Set.mem_iUnion.mp hmem with ⟨⟨β, hβ⟩, hvβ⟩
          exact not_lt_of_ge (hst_le hvβ) hβ
        have hdec := hσLim_dec (st v) hlim v hv_in hvnot
        have hw_in : w ∈ chain (st v) := by
          by_cases hown : G.owner v = opp
          · have hm := hmove hown
            dsimp only [σopp_all] at hm
            simp only [hv, ↓reduceDIte, hlim, ↓reduceIte] at hm
            rw [hm]; exact (hdec.1 hown).1
          · exact (hdec.2 hown w hedge).1
        exact ⟨⟨st v, hw_in⟩, hst_le hw_in⟩
      · let α := predSt v
        have hα : st v = α + 1 := hpredSt_spec hv hlim
        have hvnotα : v ∉ chain α := fun h =>
          not_lt_of_ge (hst_le h) (by rw [hα]; exact Order.lt_add_one_iff.mpr le_rfl)
        have hw_in : w ∈ chain (α + 1) := by
          by_cases hown : G.owner v = opp
          · have hm := hmove hown
            dsimp only [σopp_all] at hm
            simp only [hv, ↓reduceDIte, hlim, ↓reduceIte] at hm
            by_cases hvW : v ∈ stageW (chain α)
            · have hvW' : v ∈ stageW (chain (predSt v)) := hvW
              simp only [hvW', ↓reduceIte] at hm
              rw [hm, hsucc_eq α]
              exact subset_attr G opp _ (Or.inr (hstage_stay (chain α) v hvW hown))
            · have hvW' : v ∉ stageW (chain (predSt v)) := hvW
              simp only [hvW', ↓reduceIte] at hm
              have hdec := hσSucc_dec α v (hα ▸ hv_in) (fun h => h.elim hvnotα hvW)
              rw [hm]; exact (hdec.1 hown).1
          · by_cases hvW : v ∈ stageW (chain α)
            · by_cases hwα : w ∈ chain α
              · exact hchain_mono (Order.succ_eq_add_one α ▸ Order.le_succ α) hwα
              · have hwW : w ∈ stageW (chain α) :=
                  hstage_trap (chain α) v hvW hown w (by rw [hAttr_chain α]; exact hwα) hedge
                rw [hsucc_eq α]
                exact subset_attr G opp _ (Or.inr hwW)
            · have hdec := hσSucc_dec α v (hα ▸ hv_in) (fun h => h.elim hvnotα hvW)
              exact (hdec.2 hown w hedge).1
        exact ⟨⟨α + 1, hw_in⟩, hα ▸ hst_le hw_in⟩
    have hσopp_all_wins : ∀ v ∈ X₀, G.WinsFrom opp σopp_all v := by
      intro v₀ hv₀
      refine ⟨hσopp_all_strat, fun π hπ0 hfol => ?_⟩
      have hex : ∀ n, ∃ α, π n ∈ chain α := by
        intro n
        induction n with
        | zero => exact ⟨α₀, hπ0 ▸ hv₀⟩
        | succ n ih => exact (hσopp_step_le (π n) ih (π (n + 1)) (hfol.1 n) (hfol.2 n)).1
      have hanti : ∀ n, st (π (n + 1)) ≤ st (π n) :=
        fun n => (hσopp_step_le (π n) (hex n) (π (n + 1)) (hfol.1 n) (hfol.2 n)).2
      rcases exists_const_of_antitone_ordinal hanti with ⟨N, hN⟩
      let γ := st (π N)
      have hst_eq : ∀ n ≥ N, st (π n) = γ := hN
      have hnotlim : ¬ Order.IsSuccLimit γ := by
        intro hlim
        have hdec_all : ∀ k,
            attrRank G opp (⋃ β : Set.Iio γ, chain β.1) (π (N + (k + 1))) <
            attrRank G opp (⋃ β : Set.Iio γ, chain β.1) (π (N + k)) := by
          intro k
          have hst_k : st (π (N + k)) = γ := hst_eq (N + k) (by omega)
          have hmem_k : π (N + k) ∈ chain γ := hst_k ▸ hst_mem (hex (N + k))
          have hnot_k : π (N + k) ∉ (⋃ β : Set.Iio γ, chain β.1) := by
            intro hmem
            rcases Set.mem_iUnion.mp hmem with ⟨⟨β, hβ⟩, hvβ⟩
            exact not_lt_of_ge (hst_k ▸ hst_le hvβ) hβ
          have hdec := hσLim_dec γ hlim (π (N + k)) hmem_k hnot_k
          by_cases hown : G.owner (π (N + k)) = opp
          · have hm := hfol.2 (N + k) hown
            dsimp only [σopp_all] at hm
            simp only [hex (N + k), ↓reduceDIte, hst_k, hlim, ↓reduceIte] at hm
            rw [show N + (k + 1) = N + k + 1 by omega, hm]
            exact (hdec.1 hown).2
          · exact (hdec.2 hown _ (hfol.1 (N + k))).2
        rcases exists_const_of_antitone_ordinal (fun k => le_of_lt (hdec_all k)) with ⟨K, hK⟩
        exact ne_of_lt (hdec_all K) (hK (K + 1) (Nat.le_succ K))
      let α := predSt (π N)
      have hα : γ = α + 1 := hpredSt_spec (hex N) hnotlim
      have hnotα : ∀ n ≥ N, π n ∉ chain α := by
        intro n hn hmem
        have hle := hst_le hmem
        rw [hst_eq n hn, hα] at hle
        exact not_lt_of_ge hle (Order.lt_add_one_iff.mpr le_rfl)
      have hpred_eq_all : ∀ n ≥ N, predSt (π n) = α := by
        intro n hn
        have hst_n : st (π n) = α + 1 := (hst_eq n hn).trans hα
        exact hpredSt_eq (hex n) (by rw [hst_n]; exact hα ▸ hnotlim) hst_n
      -- Must eventually hit `stageW (chain α)`!
      have hhitW : ∃ M ≥ N, π M ∈ stageW (chain α) := by
        by_contra hno
        push Not at hno
        have hdec_all : ∀ k,
            attrRank G opp (chain α ∪ stageW (chain α)) (π (N + (k + 1))) <
            attrRank G opp (chain α ∪ stageW (chain α)) (π (N + k)) := by
          intro k
          have hst_k : st (π (N + k)) = α + 1 := (hst_eq (N + k) (by omega)).trans hα
          have hmem_k : π (N + k) ∈ chain (α + 1) := hst_k ▸ hst_mem (hex (N + k))
          have hnotW_k : π (N + k) ∉ stageW (chain α) := hno (N + k) (by omega)
          have hnot_k : π (N + k) ∉ chain α ∪ stageW (chain α) :=
            fun h => h.elim (hnotα (N + k) (by omega)) hnotW_k
          have hdec := hσSucc_dec α (π (N + k)) hmem_k hnot_k
          by_cases hown : G.owner (π (N + k)) = opp
          · have hm := hfol.2 (N + k) hown
            dsimp only [σopp_all] at hm
            have hnotlim_k : ¬ Order.IsSuccLimit (st (π (N + k))) := by
              rw [hst_k]; exact hα ▸ hnotlim
            have hp_eq : predSt (π (N + k)) = α := hpred_eq_all (N + k) (by omega)
            simp only [hex (N + k), ↓reduceDIte, hnotlim_k, hp_eq, hnotW_k, ↓reduceIte] at hm
            rw [show N + (k + 1) = N + k + 1 by omega, hm]
            exact (hdec.1 hown).2
          · exact (hdec.2 hown _ (hfol.1 (N + k))).2
        rcases exists_const_of_antitone_ordinal (fun k => le_of_lt (hdec_all k)) with ⟨K, hK⟩
        exact ne_of_lt (hdec_all K) (hK (K + 1) (Nat.le_succ K))
      rcases hhitW with ⟨M, hMN, hMW⟩
      have hstayW : ∀ k, π (k + M) ∈ stageW (chain α) := by
        intro k
        induction k with
        | zero => simpa using hMW
        | succ k ihk =>
          have hidx : k + M ≥ N := by omega
          have hst_k : st (π (k + M)) = α + 1 := (hst_eq (k + M) hidx).trans hα
          have hnotlim_k : ¬ Order.IsSuccLimit (st (π (k + M))) := by
            rw [hst_k]; exact hα ▸ hnotlim
          have hp_eq : predSt (π (k + M)) = α := hpred_eq_all (k + M) hidx
          have hwα : π (k + 1 + M) ∉ chain α := hnotα (k + 1 + M) (by omega)
          have hedge : G.edge (π (k + M)) (π (k + 1 + M)) := by
            have := hfol.1 (k + M)
            rwa [show k + M + 1 = k + 1 + M by omega] at this
          by_cases hown : G.owner (π (k + M)) = opp
          · have hm := hfol.2 (k + M) hown
            rw [show k + M + 1 = k + 1 + M by omega] at hm
            dsimp only [σopp_all] at hm
            simp only [hex (k + M), ↓reduceDIte, hnotlim_k, hp_eq, ihk, ↓reduceIte] at hm
            rw [hm]
            exact hstage_stay (chain α) (π (k + M)) ihk hown
          · exact hstage_trap (chain α) (π (k + M)) ihk hown (π (k + 1 + M))
              (by rw [hAttr_chain α]; exact hwα) hedge
      have hfol' : G.FollowsStrategy opp (stageσ (chain α)) (fun k => π (k + M)) := by
        refine ⟨fun k => ?_, fun k hown => ?_⟩
        · have := hfol.1 (k + M)
          rwa [show k + M + 1 = k + 1 + M by omega] at this
        · have hidx : k + M ≥ N := by omega
          have hst_k : st (π (k + M)) = α + 1 := (hst_eq (k + M) hidx).trans hα
          have hnotlim_k : ¬ Order.IsSuccLimit (st (π (k + M))) := by
            rw [hst_k]; exact hα ▸ hnotlim
          have hp_eq : predSt (π (k + M)) = α := hpred_eq_all (k + M) hidx
          have hm := hfol.2 (k + M) hown
          rw [show k + M + 1 = k + 1 + M by omega] at hm
          dsimp only [σopp_all] at hm
          simp only [hex (k + M), ↓reduceDIte, hnotlim_k, hp_eq, hstayW k, ↓reduceIte] at hm
          exact hm
      have hwinG : G.ParityWins opp (fun k => π (k + M)) :=
        hstage_win (chain α) (π M) (by simpa using hMW) (fun k => π (k + M)) (by simp) hstayW hfol'
      exact (G.parityWins_shift opp π M).mp hwinG
    -- Package `(W₀, σ₀, σ₁)` according to the parity of `m`.
    cases hp : p with
    | false =>
      have hopp : opp = true := by simp [opp, hp]
      refine ⟨X₀ᶜ, σp_all, σopp_all, ?_, ?_⟩
      · intro v hv; simpa [hp] using hσp_all_wins v hv
      · intro v hv; simpa [hopp] using hσopp_all_wins v (not_not.mp hv)
    | true =>
      have hopp : opp = false := by simp [opp, hp]
      refine ⟨X₀, σopp_all, σp_all, ?_, ?_⟩
      · intro v hv; simpa [hopp] using hσopp_all_wins v hv
      · intro v hv; simpa [hp] using hσp_all_wins v hv

end Transfinite

end Papers.arxiv_2401_06596
