module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Bonerath, Martin Nöllenburg, Soeren
   Terziadis, Markus Wallinger, Jules Wulms, "Boundary Labeling in a Circular Orbit",
   arXiv:2403.19052, https://arxiv.org/abs/2403.19052. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19052.LockedCandidatesOrder
public import Papers.arxiv_2403_19052.RealHungarian
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.2: Locked Port Candidates with Free Cyclic Order (`O(n |C|²)`)

Formalization of Section 5.2 of *Boundary Labeling in a Circular Orbit* (`arXiv:2403.19052`,
`paper.md:229–231`): exact algorithm in `Cslib.Algorithms.Lean.TimeM ℕ` for `C^locked O^free S_≡
A_≡^locked` and `C^locked O^free S_≡ A_≡^free` (via Observation 3.1).

## Formalization Note (`paper.md:231`)

Under the Section 1 non-overlapping tiling requirement (`∑ λ(p) = C`, uniform `S_≡`), any valid
port configuration must form a complete regular `n`-gon `{ wrapAngle (r + k * 2π / n) | k ∈ Fin n }`
inside the candidate set `C`. When `|C| > n`, an unconstrained minimum-weight matching in the
complete bipartite graph `K_{n, |C|}` can select non-equidistant candidates (producing overlapping
labels) or succeed even when no valid tiling exists
(`section_5_2_bipartite_matching_counterexample`).

The sharp repair decomposes `C` into its complete regular `n`-gons: each regular `n`-gon has a
unique representative root `r ∈ [0, 2π / n)`, and distinct regular `n`-gons are pairwise disjoint,
so `C` contains at most `⌊|C| / n⌋` of them (`validRoots.length * n ≤ |C|`). Extracting all roots
via `allOffsetsInCandidates` takes `O(n |C|)` time, and running the `O(n³)` Hungarian algorithm
(`hungarianReal`) on each root takes `≤ (|C| / n) * O(n³) = O(n² |C|) ≤ O(n |C|²)` time,
yielding a crossing-free optimal labeling by Lemma 3.2 (`min_perm_assignment_isCrossingFree`).

## Main definitions

* `Papers.arxiv_2403_19052.regularNgonCost`: `n × n` shortest-arc leader-length cost matrix
  between features and the regular `n`-gon rooted at `r`.
* `Papers.arxiv_2403_19052.extractRegularNgonRoots`: `O(n |C|)` extractor of all unique roots
  `r ∈ cs ∩ [0, 2π / n)` whose full regular `n`-gon lies in `cs`.
* `Papers.arxiv_2403_19052.solveLockedCandidatesFreeOrder`: exact `O(n² |C|) ≤ O(n |C|²)`
  `TimeM ℕ` solver combining `extractRegularNgonRoots` and `hungarianReal`.

## Main results

* `Papers.arxiv_2403_19052.section_5_2_bipartite_matching_counterexample`: compiling witnesses
  showing naive bipartite matching in `K_{n, |C|}` fails when `|C| > n`.
* `Papers.arxiv_2403_19052.section_5_2_locked`: exact optimality and `O(n² |C|) ≤ O(n |C|²)`
  running-time bound for `C^locked O^free S_≡ A_≡^locked`.
* `Papers.arxiv_2403_19052.section_5_2_uniformFree`: extension to `C^locked O^free S_≡ A_≡^free`
  via Observation 3.1.
-/

public section

namespace Papers.arxiv_2403_19052

open Cslib.Algorithms.Lean Cslib.Algorithms.Lean.MaxFlow

/-! ### Regular `n`-Gon Decomposition & `O(n |C|²)` Solver -/

/-- Shortest-arc leader-length cost matrix between feature `i` and slot `k` of the regular `n`-gon
rooted at angle `r`. -/
noncomputable def regularNgonCost {n : ℕ} (inst : OrbitalInstance n) (r : ℝ)
    (e : Fin n × Fin n) : ℝ :=
  leaderLengthFn (inst.features e.1)
    (arcDist (inst.features e.1).angle (r + (e.2.val : ℝ) * (twoPi / (n : ℝ))))

/-- Extract all unique representatives `r ∈ cs ∩ [0, 2π / n)` whose complete regular `n`-gon
`{ wrapAngle (r + k * 2π / n) | k : Fin n }` is contained in `cs`, in `O(n |cs|)` time. -/
noncomputable def extractRegularNgonRoots {n : ℕ} (cs : List ℝ) : TimeM ℕ (List ℝ) := by
  classical
  exact do
    TimeM.tick (n + 1)
    let regOffsets := (List.finRange n).map fun k => (k.val : ℝ) * (twoPi / (n : ℝ))
    let hits ← allOffsetsInCandidates cs regOffsets
    TimeM.tick cs.length
    pure (((cs.zip hits).filter fun p => p.2 && decide (p.1 < twoPi / (n : ℝ))).map Prod.fst)

private lemma regOffsets_mem_Ico {n : ℕ} [NeZero n] (k : Fin n) :
    0 ≤ (k.val : ℝ) * (twoPi / (n : ℝ)) ∧ (k.val : ℝ) * (twoPi / (n : ℝ)) < twoPi := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hstep : 0 < twoPi / (n : ℝ) := div_pos twoPi_pos hn
  refine ⟨mul_nonneg (Nat.cast_nonneg _) hstep.le, ?_⟩
  have hlt : (k.val : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k.isLt
  have h1 : (k.val : ℝ) * (twoPi / (n : ℝ)) < (n : ℝ) * (twoPi / (n : ℝ)) :=
    mul_lt_mul_of_pos_right hlt hstep
  rwa [mul_div_cancel₀ _ hn.ne'] at h1

private lemma extractRegularNgonRoots_spec {n : ℕ} [NeZero n] (cs : List ℝ)
    (hcs_pw : cs.Pairwise (· < ·)) (hcs_rng : ∀ c ∈ cs, 0 ≤ c ∧ c < twoPi) :
    let res := extractRegularNgonRoots (n := n) cs
    res.time ≤ 5 * n * cs.length + cs.length + n + 1 ∧
    res.ret.Nodup ∧
    (∀ r, r ∈ res.ret ↔ r ∈ cs ∧ r < twoPi / (n : ℝ) ∧
      ∀ k : Fin n, wrapAngle (r + (k.val : ℝ) * (twoPi / (n : ℝ))) ∈ cs) ∧
    res.ret.length * n ≤ cs.length := by
  classical
  intro res
  let regOffsets := (List.finRange n).map fun k => (k.val : ℝ) * (twoPi / (n : ℝ))
  have hoff_len : regOffsets.length = n := by simp [regOffsets]
  have hoff_rng : ∀ Δ ∈ regOffsets, 0 ≤ Δ ∧ Δ < twoPi := by
    intro Δ hΔ
    simp only [regOffsets, List.mem_map, List.mem_finRange, true_and] at hΔ
    rcases hΔ with ⟨k, rfl⟩
    exact regOffsets_mem_Ico k
  have hall := allOffsetsInCandidates_spec cs hcs_pw hcs_rng regOffsets hoff_rng
  have htime : res.time ≤ 5 * n * cs.length + cs.length + n + 1 := by
    dsimp only [res]
    unfold extractRegularNgonRoots
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
    have h1 := hall.1
    rw [hoff_len] at h1
    dsimp only [regOffsets] at h1
    omega
  have hret_eq : res.ret = cs.filter fun c =>
      decide (∀ Δ ∈ regOffsets, wrapAngle (c + Δ) ∈ cs) && decide (c < twoPi / (n : ℝ)) := by
    dsimp only [res]
    unfold extractRegularNgonRoots
    have h2 := hall.2
    dsimp only [regOffsets] at h2
    simp only [TimeM.ret_bind, TimeM.ret_pure, h2]
    have hzip : cs.zip (cs.map fun c => decide (∀ Δ ∈ regOffsets, wrapAngle (c + Δ) ∈ cs)) =
        cs.map fun c => (c, decide (∀ Δ ∈ regOffsets, wrapAngle (c + Δ) ∈ cs)) := by
      apply List.ext_getElem (by simp)
      intro i hi _
      simp [List.getElem_zip]
    dsimp only [regOffsets] at hzip ⊢
    rw [hzip, List.filter_map, List.map_map]
    simp only [Function.comp_def, List.map_id']
  have hcs_nd : cs.Nodup := hcs_pw.imp fun h => h.ne
  have hnd : res.ret.Nodup := by
    rw [hret_eq]
    exact hcs_nd.filter _
  have hmem : ∀ r, r ∈ res.ret ↔ r ∈ cs ∧ r < twoPi / (n : ℝ) ∧
      ∀ k : Fin n, wrapAngle (r + (k.val : ℝ) * (twoPi / (n : ℝ))) ∈ cs := by
    intro r
    rw [hret_eq, List.mem_filter]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨hr, hall_r, hlt⟩
      exact ⟨hr, hlt, fun k => hall_r _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)⟩
    · rintro ⟨hr, hlt, hall_k⟩
      refine ⟨hr, fun Δ hΔ => ?_, hlt⟩
      simp only [regOffsets, List.mem_map, List.mem_finRange, true_and] at hΔ
      rcases hΔ with ⟨k, rfl⟩
      exact hall_k k
  -- Disjoint regular `n`-gon packing bound: `res.ret.length * n ≤ cs.length`.
  have hcard : res.ret.length * n ≤ cs.length := by
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have hstep : 0 < twoPi / (n : ℝ) := div_pos twoPi_pos hn
    let f : ℝ × Fin n → ℝ := fun p => wrapAngle (p.1 + (p.2.val : ℝ) * (twoPi / (n : ℝ)))
    let S : Finset (ℝ × Fin n) := res.ret.toFinset ×ˢ (Finset.univ : Finset (Fin n))
    have hf_val : ∀ p ∈ S,
        f p = p.1 + (p.2.val : ℝ) * (twoPi / (n : ℝ)) := by
      intro p hp
      have h1 := (hmem p.1).mp (List.mem_toFinset.mp (Finset.mem_product.mp hp).1)
      have h0 := (hcs_rng p.1 h1.1).1
      have hlt_step := h1.2.1
      have hlt_twoPi : p.1 + (p.2.val : ℝ) * (twoPi / (n : ℝ)) < twoPi := by
        have hk1 : ((p.2.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast p.2.isLt
        have hmul : ((p.2.val + 1 : ℕ) : ℝ) * (twoPi / (n : ℝ)) ≤
            (n : ℝ) * (twoPi / (n : ℝ)) := mul_le_mul_of_nonneg_right hk1 hstep.le
        rw [mul_div_cancel₀ _ hn.ne'] at hmul
        push_cast at hmul
        nlinarith
      exact wrapAngle_eq_self (by linarith [mul_nonneg (Nat.cast_nonneg p.2.val) hstep.le])
        hlt_twoPi
    have hf_maps : Set.MapsTo f (S : Set (ℝ × Fin n)) (cs.toFinset : Set ℝ) := by
      intro p hp
      have hp1 : p.1 ∈ res.ret := List.mem_toFinset.mp (Finset.mem_product.mp hp).1
      exact List.mem_toFinset.mpr (((hmem p.1).mp hp1).2.2 p.2)
    have hf_inj : Set.InjOn f (S : Set (ℝ × Fin n)) := by
      intro p hp q hq heq
      rw [hf_val p hp, hf_val q hq] at heq
      have hp1 := (hmem p.1).mp (List.mem_toFinset.mp (Finset.mem_product.mp hp).1)
      have hq1 := (hmem q.1).mp (List.mem_toFinset.mp (Finset.mem_product.mp hq).1)
      have hp0 := (hcs_rng p.1 hp1.1).1
      have hq0 := (hcs_rng q.1 hq1.1).1
      have hk_eq : p.2 = q.2 := by
        apply Fin.ext
        rcases lt_trichotomy p.2.val q.2.val with hlt | he | hgt
        · have hle : ((p.2.val + 1 : ℕ) : ℝ) ≤ (q.2.val : ℝ) := by exact_mod_cast hlt
          have hmul : ((p.2.val + 1 : ℕ) : ℝ) * (twoPi / (n : ℝ)) ≤
              (q.2.val : ℝ) * (twoPi / (n : ℝ)) := mul_le_mul_of_nonneg_right hle hstep.le
          push_cast at hmul
          nlinarith [hp1.2.1]
        · exact he
        · have hle : ((q.2.val + 1 : ℕ) : ℝ) ≤ (p.2.val : ℝ) := by exact_mod_cast hgt
          have hmul : ((q.2.val + 1 : ℕ) : ℝ) * (twoPi / (n : ℝ)) ≤
              (p.2.val : ℝ) * (twoPi / (n : ℝ)) := mul_le_mul_of_nonneg_right hle hstep.le
          push_cast at hmul
          nlinarith [hq1.2.1]
      have hr_eq : p.1 = q.1 := by rw [hk_eq] at heq; linarith
      exact Prod.ext hr_eq hk_eq
    have hle := Finset.card_le_card_of_injOn f hf_maps hf_inj
    dsimp only [S] at hle
    rw [Finset.card_product, List.toFinset_card_of_nodup hnd,
      List.toFinset_card_of_nodup hcs_nd, Finset.card_univ, Fintype.card_fin] at hle
    exact hle
  exact ⟨htime, hnd, hmem, hcard⟩

private noncomputable def pickBestNgon {n : ℕ}
    (best : Option (ℝ × Finset (Fin n × Fin n) × ℝ))
    (r : ℝ) (M : Finset (Fin n × Fin n)) (cost : ℝ) :
    Option (ℝ × Finset (Fin n × Fin n) × ℝ) := by
  classical
  exact match best with
    | none => some (r, M, cost)
    | some (rb, Mb, cb) => if cost < cb then some (r, M, cost) else some (rb, Mb, cb)

private noncomputable def scanRegularNgons {n : ℕ} [NeZero n] (inst : OrbitalInstance n) :
    List ℝ → Option (ℝ × Finset (Fin n × Fin n) × ℝ) →
      TimeM ℕ (Option (ℝ × Finset (Fin n × Fin n) × ℝ))
  | [], best => pure best
  | r :: rest, best => do
    TimeM.tick 1
    let out ← hungarianReal (regularNgonCost inst r)
    let cost := matchingCost (regularNgonCost inst r) out.matching
    scanRegularNgons inst rest (pickBestNgon best r out.matching cost)

private lemma scanRegularNgons_time_le {n : ℕ} [NeZero n] (inst : OrbitalInstance n)
    (roots : List ℝ) (best : Option (ℝ × Finset (Fin n × Fin n) × ℝ)) :
    (scanRegularNgons inst roots best).time ≤
      roots.length * (4 * n ^ 3 + 4 * n ^ 2 + 2 * n + 1) := by
  induction roots generalizing best with
  | nil => simp [scanRegularNgons, TimeM.time_pure]
  | cons r rest ih =>
    unfold scanRegularNgons
    simp only [TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have hhg := hungarianReal_time_le (regularNgonCost inst r)
    have hrec := ih (pickBestNgon best r (hungarianReal (regularNgonCost inst r)).ret.matching
      (matchingCost (regularNgonCost inst r)
        (hungarianReal (regularNgonCost inst r)).ret.matching))
    nlinarith

private lemma scanRegularNgons_spec {n : ℕ} [NeZero n] (inst : OrbitalInstance n)
    (roots : List ℝ) (best : Option (ℝ × Finset (Fin n × Fin n) × ℝ))
    (hbest : ∀ rb Mb cb, best = some (rb, Mb, cb) →
      IsMinCostPerfectMatching (fun _ => true) (regularNgonCost inst rb) Mb ∧
      cb = matchingCost (regularNgonCost inst rb) Mb) :
    let res := (scanRegularNgons inst roots best).ret
    (∀ r M c, res = some (r, M, c) →
      (best = some (r, M, c) ∨ r ∈ roots) ∧
      IsMinCostPerfectMatching (fun _ => true) (regularNgonCost inst r) M ∧
      c = matchingCost (regularNgonCost inst r) M) ∧
    (∀ r M c, res = some (r, M, c) → ∀ rb Mb cb, best = some (rb, Mb, cb) → c ≤ cb) ∧
    (∀ r ∈ roots, ∃ r' M' c', res = some (r', M', c') ∧
      ∀ τ : Equiv.Perm (Fin n), c' ≤ ∑ u, regularNgonCost inst r (u, τ u)) := by
  classical
  induction roots generalizing best with
  | nil =>
    simp only [scanRegularNgons, TimeM.ret_pure, List.not_mem_nil, or_false,
      false_implies, implies_true, and_true]
    refine ⟨fun r M c h => ⟨h, hbest r M c h⟩,
      fun r M c h rb Mb cb h2 => by rw [h] at h2; cases h2; exact le_rfl⟩
  | cons r₁ rest ih =>
    unfold scanRegularNgons
    simp only [TimeM.ret_bind]
    set out := (hungarianReal (regularNgonCost inst r₁)).ret
    set cost := matchingCost (regularNgonCost inst r₁) out.matching
    set nextBest := pickBestNgon best r₁ out.matching cost
    have hcor := hungarianReal_correct (regularNgonCost inst r₁)
    have hperm := hungarianReal_perm (regularNgonCost inst r₁)
    have hnb_inv : ∀ rb Mb cb, nextBest = some (rb, Mb, cb) →
        (best = some (rb, Mb, cb) ∨ rb = r₁) ∧
        IsMinCostPerfectMatching (fun _ => true) (regularNgonCost inst rb) Mb ∧
        cb = matchingCost (regularNgonCost inst rb) Mb := by
      intro rb Mb cb h
      cases best with
      | none =>
        simp only [nextBest, pickBestNgon, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl, rfl⟩
        exact ⟨Or.inr rfl, hcor.1, rfl⟩
      | some b =>
        rcases b with ⟨r0, M0, c0⟩
        simp only [nextBest, pickBestNgon] at h
        split_ifs at h with hlt
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨Or.inr rfl, hcor.1, rfl⟩
        · simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl, rfl⟩
          exact ⟨Or.inl rfl, hbest r0 M0 c0 rfl⟩
    have hnb_le_best : ∀ rb Mb cb, best = some (rb, Mb, cb) →
        ∃ r' M' c', nextBest = some (r', M', c') ∧ c' ≤ cb := by
      intro rb Mb cb h
      simp only [nextBest, h, pickBestNgon]
      split_ifs with hlt
      · exact ⟨r₁, out.matching, cost, rfl, hlt.le⟩
      · exact ⟨rb, Mb, cb, rfl, le_rfl⟩
    have hnb_le_r1 : ∃ r' M' c', nextBest = some (r', M', c') ∧ c' ≤ cost := by
      cases best with
      | none => exact ⟨r₁, out.matching, cost, rfl, le_rfl⟩
      | some b =>
        rcases b with ⟨r0, M0, c0⟩
        simp only [nextBest, pickBestNgon]
        split_ifs with hlt
        · exact ⟨r₁, out.matching, cost, rfl, le_rfl⟩
        · exact ⟨r0, M0, c0, rfl, not_lt.mp hlt⟩
    have hrec := ih nextBest (fun rb Mb cb h => (hnb_inv rb Mb cb h).2)
    have hne_pres : ∀ (rs : List ℝ) (bst : Option (ℝ × Finset (Fin n × Fin n) × ℝ)),
        bst ≠ none → (scanRegularNgons inst rs bst).ret ≠ none := by
      intro rs
      induction rs with
      | nil => intro bst h; simpa [scanRegularNgons, TimeM.ret_pure] using h
      | cons rx rxs ih' =>
        intro bst hbst
        unfold scanRegularNgons; simp only [TimeM.ret_bind]
        apply ih'
        cases bst with
        | none => simp [pickBestNgon]
        | some b => rcases b with ⟨r0, M0, c0⟩; simp only [pickBestNgon]; split_ifs <;> simp
    refine ⟨?_, ?_, ?_⟩
    · intro r M c hres
      obtain ⟨hor, hmin, hcost⟩ := hrec.1 r M c hres
      refine ⟨?_, hmin, hcost⟩
      rcases hor with hnb | hmem
      · rcases (hnb_inv r M c hnb).1 with hb | rfl
        · exact Or.inl hb
        · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inr (List.mem_cons_of_mem _ hmem)
    · intro r M c hres rb Mb cb hbest_eq
      obtain ⟨r', M', c', hnb_eq, hc'_le⟩ := hnb_le_best rb Mb cb hbest_eq
      exact (hrec.2.1 r M c hres r' M' c' hnb_eq).trans hc'_le
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | htail
      · obtain ⟨r', M', c', hnb_eq, hc'_le⟩ := hnb_le_r1
        have hres_ne : (scanRegularNgons inst rest nextBest).ret ≠ none :=
          hne_pres rest nextBest (by rw [hnb_eq]; simp)
        rcases Option.ne_none_iff_exists'.mp hres_ne with ⟨⟨rr, Mr, cr⟩, hres_eq⟩
        refine ⟨rr, Mr, cr, hres_eq, fun τ => ?_⟩
        obtain ⟨σ, _, hcost_σ, hσ_min⟩ := hperm
        have h1 := hrec.2.1 rr Mr cr hres_eq r' M' c' hnb_eq
        have h2 := hσ_min τ
        linarith
      · exact hrec.2.2 r htail

/-- **Section 5.2 Exact `O(n² |C|) ≤ O(n |C|²)` Algorithm (`paper.md:229–231`)** in
`Cslib.Algorithms.Lean.TimeM ℕ`:
1. If `cs.length < n`, returns `none` immediately (`O(1)`).
2. Otherwise extracts all `≤ ⌊|cs| / n⌋` disjoint complete regular `n`-gons contained in `cs` via
   `extractRegularNgonRoots` (`O(n |cs|)`).
3. Runs `hungarianReal` (`O(n³)`) on each regular `n`-gon and returns the minimum-cost root,
   perfect matching, and total leader length. -/
noncomputable def solveLockedCandidatesFreeOrder {n : ℕ} [NeZero n] (inst : OrbitalInstance n)
    (cs : List ℝ) : TimeM ℕ (Option (ℝ × Finset (Fin n × Fin n) × ℝ)) := do
  TimeM.tick 1
  if cs.length < n then
    pure none
  else do
    let roots ← extractRegularNgonRoots (n := n) cs
    scanRegularNgons inst roots none

/-- Every wrapped angle `ψ₀ ∈ [0, 2π)` has a unique regular `n`-gon shift in `[0, 2π / n)`. -/
private lemma exists_regular_shift_lt {n : ℕ} [NeZero n] (ψ₀ : ℝ) :
    ∃ m : Fin n,
      wrapAngle (ψ₀ + (m.val : ℝ) * (twoPi / (n : ℝ))) < twoPi / (n : ℝ) := by
  have hn_pos : 0 < n := NeZero.pos n
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hstep : 0 < twoPi / (n : ℝ) := div_pos twoPi_pos hn
  set w := wrapAngle ψ₀
  have hw0 : 0 ≤ w := wrapAngle_nonneg ψ₀
  have hw1 : w < twoPi := wrapAngle_lt_twoPi ψ₀
  let q : ℕ := Nat.floor (w / (twoPi / (n : ℝ)))
  have hq_le : (q : ℝ) ≤ w / (twoPi / (n : ℝ)) := Nat.floor_le (div_nonneg hw0 hstep.le)
  have hq_lt_succ : w / (twoPi / (n : ℝ)) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hq_lt_n : q < n := by
    have hdiv_lt : w / (twoPi / (n : ℝ)) < (n : ℝ) := by
      rw [div_lt_iff₀ hstep, mul_div_cancel₀ _ hn.ne']
      exact hw1
    exact_mod_cast hq_le.trans_lt hdiv_lt
  have hq_mul_le : (q : ℝ) * (twoPi / (n : ℝ)) ≤ w := (le_div_iff₀ hstep).mp hq_le
  have hw_lt_q1 : w < (q : ℝ) * (twoPi / (n : ℝ)) + twoPi / (n : ℝ) := by
    have h := (div_lt_iff₀ hstep).mp hq_lt_succ
    linarith
  by_cases hq0 : q = 0
  · refine ⟨⟨0, hn_pos⟩, ?_⟩
    simp only [Nat.cast_zero, zero_mul, add_zero]
    rw [hq0] at hw_lt_q1
    simpa [w] using hw_lt_q1
  · refine ⟨⟨n - q, by omega⟩, ?_⟩
    have hwrap_eq : wrapAngle (ψ₀ + ((n - q : ℕ) : ℝ) * (twoPi / (n : ℝ))) =
        w - (q : ℝ) * (twoPi / (n : ℝ)) := by
      rw [← wrapAngle_add_wrapAngle_left, Nat.cast_sub (by omega : q ≤ n)]
      have hsimp : w + ((n : ℝ) - (q : ℝ)) * (twoPi / (n : ℝ)) =
          (w - (q : ℝ) * (twoPi / (n : ℝ))) + twoPi := by
        field_simp [hn.ne']; ring
      rw [hsimp, wrapAngle_add_twoPi]
      exact wrapAngle_eq_self (by linarith)
        (by linarith [twoPi_pos, mul_nonneg (Nat.cast_nonneg q) hstep.le])
    rw [hwrap_eq]
    linarith

/-- **Section 5.2 Main Theorem (`C^locked O^free S_≡ A_≡^locked`, `paper.md:229–231`)**:
Given any `C^locked O^free S_≡ A_≡^locked` instance `inst` (`n ≥ 1`) with distinct feature radii
and canonical circular-sorted wrapped candidate list `cs` of `C`:
1. `solveLockedCandidatesFreeOrder` runs in `O(n² |C|)` time
   (`≤ (4 * n² + 9 * n + 4) * cs.length + n + 2`) and in `O(n |C|²)` time
   (`≤ 17 * n * cs.length² + n + 2`),
2. It returns `none` iff no valid crossing-free labeling of `inst` exists,
3. When it returns `some (r, M, cost)`, the matching `M = permMatching σ` yields a strictly
   crossing-free optimal labeling `Lstar` of `inst` (via Lemma 3.2,
   `min_perm_assignment_isCrossingFree`) attaining minimum total leader length `cost`. -/
theorem section_5_2_locked {n : ℕ} [NeZero n] {inst : OrbitalInstance n}
    {C : Finset ℝ} (hcand : inst.candMode = .locked C)
    (hord : inst.orderMode = .free)
    (hsz : inst.sizeMode = .uniform)
    {k₀ : ℝ} (hk0 : 0 ≤ k₀) (hk1 : k₀ ≤ 1)
    (hanc : inst.anchorMode = .uniformLocked k₀ hk0 hk1)
    (hdr : DistinctRadii inst)
    {cs : List ℝ} (hcs : IsSortedWrappedCandidates C cs) :
    let res := solveLockedCandidatesFreeOrder inst cs
    res.time ≤ (4 * n ^ 2 + 9 * n + 4) * cs.length + (n + 2) ∧
    res.time ≤ 17 * n * cs.length ^ 2 + (n + 2) ∧
    (res.ret = none ↔ ¬ ∃ L : RawLabeling inst, IsValidLabeling inst L) ∧
    (∀ r M cost, res.ret = some (r, M, cost) →
      ∃ Lstar : RawLabeling inst, IsOptimalLabeling inst Lstar ∧ Lstar.totalLength = cost) := by
  classical
  intro res
  have hn_pos : 0 < n := NeZero.pos n
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hstep : 0 < twoPi / (n : ℝ) := div_pos twoPi_pos hn
  -- Build a valid crossing-free labeling from any valid root `r` and optimal permutation `σ`.
  have hbuild_valid : ∀ (r : ℝ),
      (∀ k : Fin n, wrapAngle (r + (k.val : ℝ) * (twoPi / (n : ℝ))) ∈ cs) →
      ∀ (σ : Equiv.Perm (Fin n)),
      (∀ τ : Equiv.Perm (Fin n),
        ∑ u, regularNgonCost inst r (u, σ u) ≤ ∑ u, regularNgonCost inst r (u, τ u)) →
      ∃ L : RawLabeling inst, IsValidLabeling inst L ∧
        L.totalLength = ∑ u, regularNgonCost inst r (u, σ u) := by
    intro r hr_in σ hσ_min
    let ports : Fin n → ℝ := fun k => r + (k.val : ℝ) * (twoPi / (n : ℝ))
    have hports_inj : Function.Injective fun k : Fin n => wrapAngle (ports k) := by
      intro k₁ k₂ heq
      dsimp only at heq
      have hccw : ccwDist r (ports k₁) = ccwDist r (ports k₂) := by
        rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_left, heq,
          wrapAngle_sub_wrapAngle_left]
      have hval : ∀ k : Fin n, ccwDist r (ports k) = (k.val : ℝ) * (twoPi / (n : ℝ)) := fun k => by
        have hb := regOffsets_mem_Ico k
        rw [ccwDist_eq_wrapAngle, show ports k - r = (k.val : ℝ) * (twoPi / (n : ℝ)) by
          dsimp only [ports]; ring, wrapAngle_eq_self hb.1 hb.2]
      rw [hval k₁, hval k₂] at hccw
      have heq_nat : (k₁.val : ℝ) = (k₂.val : ℝ) := mul_right_cancel₀ hstep.ne' hccw
      exact Fin.ext (Nat.cast_injective heq_nat)
    let L : RawLabeling inst :=
      { baseAngle := r - k₀ * (twoPi / (n : ℝ))
        order := σ.symm
        ratios := fun _ => k₀
        ratios_nonneg := fun _ => hk0
        ratios_le_one := fun _ => hk1
        dirs := fun i => shortestDir (inst.features i).angle (ports (σ i)) }
    have hport_L : ∀ i : Fin n, L.portAngle i = ports (σ i) := by
      intro i
      have h := L.portAngle_uniform hsz (ρ := k₀) (fun _ => rfl) (σ i)
      dsimp only [L] at h
      rw [Equiv.symm_apply_apply] at h
      rw [h]; dsimp only [ports]; ring
    have hcosa : L.SatisfiesCOSA := by
      rw [RawLabeling.satisfiesCOSA_iff, hcand, hord, hanc]
      refine ⟨fun i => ?_, trivial, fun _ => rfl⟩
      have hmem := (hcs.mem_iff _).mp (hr_in (σ i))
      rcases hmem with ⟨c, hc, hwrap⟩
      exact ⟨c, hc, by rw [hport_L i]; exact hwrap.symm⟩
    have hcf : L.IsCrossingFree := by
      rw [RawLabeling.isCrossingFree_iff]
      have h32 := min_perm_assignment_isCrossingFree inst.features ((distinctRadii_iff inst).mp hdr)
        ports hports_inj σ hσ_min
      intro i j hij
      have hlead : ∀ u : Fin n, L.leader u =
          ⟨ports (σ u), shortestDir (inst.features u).angle (ports (σ u))⟩ := fun u => by
        rw [RawLabeling.leader_eq, hport_L u]
      rw [hlead i, hlead j]
      exact h32 i j hij
    have hlen : L.totalLength = ∑ u, regularNgonCost inst r (u, σ u) := by
      rw [RawLabeling.totalLength_eq]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Leader.length_eq, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
        RawLabeling.leader_dir, hport_L u]
      simp only [L, directedAngle_shortestDir, regularNgonCost, ports]
    exact ⟨L, (isValidLabeling_iff inst L).mpr ⟨hcosa, hcf⟩, hlen⟩
  -- Helper: every valid labeling `L` has `n ≤ cs.length`, a valid root `r`, and a permutation `τ`
  -- with `∑ u, regularNgonCost inst r (u, τ u) ≤ L.totalLength`.
  have hfrom_valid : ∀ L : RawLabeling inst, IsValidLabeling inst L →
      n ≤ cs.length ∧
      ∃ (r : ℝ) (τ : Equiv.Perm (Fin n)),
        r ∈ cs ∧ r < twoPi / (n : ℝ) ∧
        (∀ k : Fin n, wrapAngle (r + (k.val : ℝ) * (twoPi / (n : ℝ))) ∈ cs) ∧
        ∑ u, regularNgonCost inst r (u, τ u) ≤ L.totalLength := by
    intro L hval
    have hval_split := (isValidLabeling_iff inst L).mp hval
    have hcosa := (RawLabeling.satisfiesCOSA_iff L).mp hval_split.1
    have hcands : ∀ i, ∃ c ∈ C, wrapAngle (L.portAngle i) = wrapAngle c := by
      have h := hcosa.1; rw [hcand] at h; exact h
    have hρ : ∀ i, L.ratios i = k₀ := by
      have h := hcosa.2.2; rw [hanc] at h; exact h
    have hport_in_cs : ∀ i : Fin n, wrapAngle (L.portAngle i) ∈ cs := fun i => by
      rw [hcs.mem_iff]
      rcases hcands i with ⟨c, hc, hw⟩
      exact ⟨c, hc, hw.symm⟩
    have hport_inj : Function.Injective fun i : Fin n => wrapAngle (L.portAngle i) := by
      intro i j heq
      by_contra hne
      have hdisj := (RawLabeling.isCrossingFree_iff L).mp hval_split.2 i j hne
      have hne_r : (inst.features i).radius ≠ (inst.features j).radius :=
        fun h => hne ((distinctRadii_iff inst).mp hdr h)
      have hne_p := ((disjoint_leaderTrace_iff_of_ne_radius hne_r (L.leader i) (L.leader j)).mp
        hdisj).1
      rw [RawLabeling.leader_portAngle, RawLabeling.leader_portAngle] at hne_p
      exact hne_p heq
    have hle_len : n ≤ cs.length := by
      have hmaps : Set.MapsTo (fun i : Fin n => wrapAngle (L.portAngle i))
          ((Finset.univ : Finset (Fin n)) : Set (Fin n)) (cs.toFinset : Set ℝ) :=
        fun i _ => List.mem_toFinset.mpr (hport_in_cs i)
      have hcard := Finset.card_le_card_of_injOn _ hmaps (hport_inj.injOn)
      rw [Finset.card_univ, Fintype.card_fin, List.toFinset_card_of_nodup
        (hcs.pairwise.imp fun h => h.ne)] at hcard
      exact hcard
    set ψ₀ := L.portAngle (L.order ⟨0, hn_pos⟩)
    have hport_slot : ∀ k : Fin n,
        L.portAngle (L.order k) = ψ₀ + (k.val : ℝ) * (twoPi / (n : ℝ)) := by
      intro k
      have hk := L.portAngle_uniform hsz hρ k
      have h0 := L.portAngle_uniform hsz hρ ⟨0, hn_pos⟩
      dsimp only [ψ₀]; rw [hk, h0]; simp; ring
    obtain ⟨m, hm_lt⟩ := exists_regular_shift_lt (n := n) ψ₀
    set r := wrapAngle (ψ₀ + (m.val : ℝ) * (twoPi / (n : ℝ)))
    have hr_eq_port : r = wrapAngle (L.portAngle (L.order m)) := by
      rw [hport_slot m]
    have hr_in_cs : r ∈ cs := hr_eq_port ▸ hport_in_cs (L.order m)
    -- Shifted slot `k` from `r` matches `L.order ⟨(m + k) % n, _⟩`.
    have hshift_wrap : ∀ k : Fin n,
        wrapAngle (r + (k.val : ℝ) * (twoPi / (n : ℝ))) =
          wrapAngle (L.portAngle (L.order ⟨(m.val + k.val) % n, Nat.mod_lt _ hn_pos⟩)) := by
      intro k
      rw [hport_slot, show r = wrapAngle (ψ₀ + (m.val : ℝ) * (twoPi / (n : ℝ))) from rfl,
        wrapAngle_add_wrapAngle_left]
      dsimp only
      by_cases hsum : m.val + k.val < n
      · rw [Nat.mod_eq_of_lt hsum, Nat.cast_add]; ring_nf
      · have hmod : (m.val + k.val) % n = m.val + k.val - n := by
          conv_lhs => rw [show m.val + k.val = (m.val + k.val - n) + n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod, Nat.cast_sub (by omega), Nat.cast_add]
        have hdiff : ψ₀ + ((m.val : ℝ) + (k.val : ℝ) - (n : ℝ)) * (twoPi / (n : ℝ)) =
            (ψ₀ + (m.val : ℝ) * (twoPi / (n : ℝ)) + (k.val : ℝ) * (twoPi / (n : ℝ))) - twoPi := by
          field_simp [hn.ne']; ring
        rw [hdiff, wrapAngle_sub_twoPi]
    have hr_all : ∀ k : Fin n, wrapAngle (r + (k.val : ℝ) * (twoPi / (n : ℝ))) ∈ cs := fun k => by
      rw [hshift_wrap k]; exact hport_in_cs _
    -- Permutation `τ i = (L.order.symm i - m) mod n` maps `i` to its slot in `r`'s regular `n`-gon.
    let τFun : Fin n → Fin n := fun i =>
      ⟨((L.order.symm i).val + n - m.val) % n, Nat.mod_lt _ hn_pos⟩
    have hτ_inv : ∀ i : Fin n, (m.val + (τFun i).val) % n = (L.order.symm i).val := by
      intro i
      have h1 := (L.order.symm i).isLt
      have h2 := m.isLt
      dsimp only [τFun]
      by_cases hge : m.val ≤ (L.order.symm i).val
      · have hinner : ((L.order.symm i).val + n - m.val) % n = (L.order.symm i).val - m.val := by
          rw [show (L.order.symm i).val + n - m.val = ((L.order.symm i).val - m.val) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hinner, Nat.add_sub_cancel' hge, Nat.mod_eq_of_lt h1]
      · have hinner : ((L.order.symm i).val + n - m.val) % n =
            (L.order.symm i).val + n - m.val := Nat.mod_eq_of_lt (by omega)
        rw [hinner,
          show m.val + ((L.order.symm i).val + n - m.val) = (L.order.symm i).val + n by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h1]
    have hτ_inj : Function.Injective τFun := by
      intro i j h
      have h1 := hτ_inv i
      have h2 := hτ_inv j
      rw [h] at h1
      exact L.order.symm.injective (Fin.ext (h1.symm.trans h2))
    let τ : Equiv.Perm (Fin n) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
    have hτ_port : ∀ i : Fin n,
        wrapAngle (r + ((τ i).val : ℝ) * (twoPi / (n : ℝ))) = wrapAngle (L.portAngle i) := by
      intro i
      rw [hshift_wrap (τ i)]
      have hfin : (⟨(m.val + (τ i).val) % n, Nat.mod_lt _ hn_pos⟩ : Fin n) = L.order.symm i :=
        Fin.ext (hτ_inv i)
      rw [hfin, Equiv.apply_symm_apply]
    have hcost_le : ∑ u, regularNgonCost inst r (u, τ u) ≤ L.totalLength := by
      rw [RawLabeling.totalLength_eq]
      refine Finset.sum_le_sum fun u _ => ?_
      rw [Leader.length_eq, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
        RawLabeling.leader_dir, regularNgonCost, leaderLengthFn_eq, leaderLengthFn_eq]
      have harc : arcDist (inst.features u).angle (r + ((τ u).val : ℝ) * (twoPi / (n : ℝ))) =
          arcDist (inst.features u).angle (L.portAngle u) := by
        rw [arcDist_eq_min, arcDist_eq_min]
        congr 1
        · rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_left,
            hτ_port u, wrapAngle_sub_wrapAngle_left]
        · rw [cwDist_eq_wrapAngle, cwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_right,
            hτ_port u, wrapAngle_sub_wrapAngle_right]
      rw [harc]
      have hle := arcDist_le_directedAngle (L.dirs u) (inst.features u).angle (L.portAngle u)
      nlinarith [(inst.features u).radius_pos]
    exact ⟨hle_len, r, τ, hr_in_cs, hm_lt, hr_all, hcost_le⟩
  -- Now split on `cs.length < n`.
  by_cases hlt_len : cs.length < n
  · have htime1 : res.time = 1 := by
      simp [res, solveLockedCandidatesFreeOrder, hlt_len]
    have hret1 : res.ret = none := by
      simp [res, solveLockedCandidatesFreeOrder, hlt_len]
    refine ⟨by omega, by omega, ?_, fun _ _ _ h => by rw [hret1] at h; cases h⟩
    rw [hret1]
    simp only [true_iff]
    rintro ⟨L, hval⟩
    exact absurd (hfrom_valid L hval).1 (not_le.mpr hlt_len)
  · have hge_len : n ≤ cs.length := not_lt.mp hlt_len
    have hex := extractRegularNgonRoots_spec (n := n) cs hcs.pairwise hcs.mem_Ico
    set roots := (extractRegularNgonRoots (n := n) cs).ret
    have hsc_time := scanRegularNgons_time_le inst roots none
    have hsc_spec := scanRegularNgons_spec inst roots none (fun _ _ _ h => by cases h)
    have htime_n2C : res.time ≤ (4 * n ^ 2 + 9 * n + 4) * cs.length + (n + 2) := by
      have hres_t : res.time = 1 + (extractRegularNgonRoots (n := n) cs).time +
          (scanRegularNgons inst roots none).time := by
        simp [res, solveLockedCandidatesFreeOrder, hlt_len, TimeM.time_bind, TimeM.time_tick,
          roots]
        omega
      have hmul_bound : roots.length * (4 * n ^ 3 + 4 * n ^ 2 + 2 * n + 1) ≤
          cs.length * (4 * n ^ 2 + 4 * n + 3) := by
        have h1 : 4 * n ^ 3 + 4 * n ^ 2 + 2 * n + 1 ≤ n * (4 * n ^ 2 + 4 * n + 3) := by
          have : 1 ≤ n := hn_pos
          have hexp : n * (4 * n ^ 2 + 4 * n + 3) = 4 * n ^ 3 + 4 * n ^ 2 + 3 * n := by ring
          omega
        calc
          roots.length * (4 * n ^ 3 + 4 * n ^ 2 + 2 * n + 1)
            ≤ roots.length * (n * (4 * n ^ 2 + 4 * n + 3)) := Nat.mul_le_mul_left _ h1
          _ = (roots.length * n) * (4 * n ^ 2 + 4 * n + 3) := by ring
          _ ≤ cs.length * (4 * n ^ 2 + 4 * n + 3) := Nat.mul_le_mul_right _ hex.2.2.2
      nlinarith [hex.1, hsc_time]
    have htime_nC2 : res.time ≤ 17 * n * cs.length ^ 2 + (n + 2) := by
      have h1 : 4 * n ^ 2 + 9 * n + 4 ≤ 17 * n * cs.length := by
        have hsq : n ^ 2 ≤ n * cs.length := by
          rw [sq]; exact Nat.mul_le_mul_left n hge_len
        have h1n : 1 ≤ n := hn_pos
        have h1c : 1 ≤ cs.length := le_trans hn_pos hge_len
        nlinarith
      have h2 : (4 * n ^ 2 + 9 * n + 4) * cs.length ≤ (17 * n * cs.length) * cs.length :=
        Nat.mul_le_mul_right cs.length h1
      have h3 : (17 * n * cs.length) * cs.length = 17 * n * cs.length ^ 2 := by ring
      omega
    have hret_eq : res.ret = (scanRegularNgons inst roots none).ret := by
      simp [res, solveLockedCandidatesFreeOrder, hlt_len, TimeM.ret_bind, roots]
    refine ⟨htime_n2C, htime_nC2, ?_, ?_⟩
    · constructor
      · rintro hnone ⟨L, hval⟩
        obtain ⟨_, r, τ, hr_in, hr_lt, hr_all, _⟩ := hfrom_valid L hval
        have hr_mem : r ∈ roots := (hex.2.2.1 r).mpr ⟨hr_in, hr_lt, hr_all⟩
        obtain ⟨r', M', c', hsome, _⟩ := hsc_spec.2.2 r hr_mem
        rw [← hret_eq, hnone] at hsome
        cases hsome
      · intro hno
        by_contra hne
        rcases Option.ne_none_iff_exists'.mp hne with ⟨⟨r, M, cost⟩, hsome⟩
        rw [hret_eq] at hsome
        obtain ⟨hor, hmin, _⟩ := hsc_spec.1 r M cost hsome
        have hr_mem : r ∈ roots := hor.resolve_left (by simp)
        have hr_all := ((hex.2.2.1 r).mp hr_mem).2.2
        obtain ⟨σ, hσ⟩ := exists_eq_permMatching hmin.1
        have hσ_min : ∀ τ : Equiv.Perm (Fin n),
            ∑ u, regularNgonCost inst r (u, σ u) ≤ ∑ u, regularNgonCost inst r (u, τ u) := by
          intro τ
          have hle := hmin.2 (permMatching τ) (isPerfectMatching_permMatching τ)
          rwa [hσ, matchingCost_permMatching, matchingCost_permMatching] at hle
        obtain ⟨L, hval, _⟩ := hbuild_valid r hr_all σ hσ_min
        exact hno ⟨L, hval⟩
    · intro r M cost hsome
      rw [hret_eq] at hsome
      obtain ⟨hor, hmin, hcost_eq⟩ := hsc_spec.1 r M cost hsome
      have hr_mem : r ∈ roots := hor.resolve_left (by simp)
      have hr_all := ((hex.2.2.1 r).mp hr_mem).2.2
      obtain ⟨σ, hσ⟩ := exists_eq_permMatching hmin.1
      have hσ_min : ∀ τ : Equiv.Perm (Fin n),
          ∑ u, regularNgonCost inst r (u, σ u) ≤ ∑ u, regularNgonCost inst r (u, τ u) := by
        intro τ
        have hle := hmin.2 (permMatching τ) (isPerfectMatching_permMatching τ)
        rwa [hσ, matchingCost_permMatching, matchingCost_permMatching] at hle
      obtain ⟨Lstar, hval_star, hlen_star⟩ := hbuild_valid r hr_all σ hσ_min
      have hlen_cost : Lstar.totalLength = cost := by
        rw [hlen_star, hcost_eq, hσ, matchingCost_permMatching]
      refine ⟨Lstar, (isOptimalLabeling_iff inst Lstar).mpr ⟨hval_star, fun L' hval' => ?_⟩,
        hlen_cost⟩
      obtain ⟨_, r', τ', hr'_in, hr'_lt, hr'_all, hτ'_le⟩ := hfrom_valid L' hval'
      have hr'_mem : r' ∈ roots := (hex.2.2.1 r').mpr ⟨hr'_in, hr'_lt, hr'_all⟩
      obtain ⟨r'', M'', c'', hsome'', hc''_le⟩ := hsc_spec.2.2 r' hr'_mem
      rw [hsome] at hsome''
      cases hsome''
      have h1 := hc''_le τ'
      linarith

/-- **Section 5.2 Uniform-Free Extension (`C^locked O^free S_≡ A_≡^free`, `paper.md:231`)**:
By Observation 3.1 (`observation_3_1_free`), fixing uniform anchor ratio `0` reduces
`C^locked O^free S_≡ A_≡^free` directly to `solveLockedCandidatesFreeOrder` in
`O(n² |C|) ≤ O(n |C|²)` time. -/
theorem section_5_2_uniformFree {n : ℕ} [NeZero n] {inst : OrbitalInstance n}
    {C : Finset ℝ} (hcand : inst.candMode = .locked C)
    (hord : inst.orderMode = .free)
    (hsz : inst.sizeMode = .uniform)
    (hanc : inst.anchorMode = .uniformFree)
    (hdr : DistinctRadii inst)
    {cs : List ℝ} (hcs : IsSortedWrappedCandidates C cs) :
    let instLocked : OrbitalInstance n :=
      { inst with anchorMode := .uniformLocked 0 le_rfl zero_le_one }
    let res := solveLockedCandidatesFreeOrder instLocked cs
    res.time ≤ (4 * n ^ 2 + 9 * n + 4) * cs.length + (n + 2) ∧
    res.time ≤ 17 * n * cs.length ^ 2 + (n + 2) ∧
    (res.ret = none ↔ ¬ ∃ L : RawLabeling inst, IsValidLabeling inst L) ∧
    (∀ r M cost, res.ret = some (r, M, cost) →
      ∃ Lstar : RawLabeling inst, IsOptimalLabeling inst Lstar ∧ Lstar.totalLength = cost) := by
  intro instLocked res
  have hdrL : DistinctRadii instLocked :=
    (distinctRadii_iff instLocked).mpr ((distinctRadii_iff inst).mp hdr)
  have h52 := section_5_2_locked (inst := instLocked) hcand hord hsz le_rfl zero_le_one rfl hdrL hcs
  have hobs := observation_3_1_free inst.disk inst.features inst.sum_labelLen
    (inst.size_compat hsz) inst.candMode inst.orderMode le_rfl zero_le_one
  have hinst_eq : (⟨inst.disk, inst.features, inst.sum_labelLen, inst.candMode, inst.orderMode,
      .uniform, fun _ => inst.size_compat hsz, .uniformFree⟩ : OrbitalInstance n) = inst := by
    cases inst with | mk d f hs cm om sm sc am =>
      dsimp only at hsz hanc; subst hsz; subst hanc; rfl
  have hlocked_eq : (⟨inst.disk, inst.features, inst.sum_labelLen, inst.candMode, inst.orderMode,
      .uniform, fun _ => inst.size_compat hsz, .uniformLocked 0 le_rfl zero_le_one⟩ :
      OrbitalInstance n) = instLocked := by
    cases inst with | mk d f hs cm om sm sc am =>
      dsimp only at hsz; subst hsz; rfl
  rw [hinst_eq, hlocked_eq] at hobs
  refine ⟨h52.1, h52.2.1, ?_, ?_⟩
  · rw [h52.2.2.1]
    constructor
    · rintro hno ⟨L, hval⟩
      obtain ⟨L', hval', _⟩ := hobs.1 L hval
      exact hno ⟨L', hval'⟩
    · rintro hno ⟨L', hval'⟩
      obtain ⟨L, hval, _⟩ := hobs.2 L' hval'
      exact hno ⟨L, hval⟩
  · intro r M cost hsome
    obtain ⟨L', hopt', hlen'⟩ := h52.2.2.2 r M cost hsome
    have hopt'_split := (isOptimalLabeling_iff instLocked L').mp hopt'
    obtain ⟨Lstar, hval_star, hlen_eq⟩ := hobs.2 L' hopt'_split.1
    refine ⟨Lstar, (isOptimalLabeling_iff inst Lstar).mpr ⟨hval_star, fun L'' hval'' => ?_⟩,
      by linarith⟩
    obtain ⟨L''', hval''', hlen'''⟩ := hobs.1 L'' hval''
    have hle := hopt'_split.2 L''' hval'''
    linarith

/-! ### Formalization Note Witness: Naive Matching Fails When `|C| > n` (`paper.md:231`) -/

/-- Counterexample instance 1 (`n = 2`, `C = {0, π / 2, π}`): disk of circumference `2`
(`R = 1 / π`) with two unit-length labels at `(1 / (4π), π / 8)` and `(1 / (3π), 3π / 8)`. -/
noncomputable def matchingOverlapInstance : OrbitalInstance 2 where
  disk := ⟨0, 2, two_pos⟩
  features := fun i =>
    match i with
    | ⟨0, _⟩ => ⟨1 / (4 * Real.pi), Real.pi / 8, 1, by positivity, by
        rw [Disk.radius_eq]
        change 1 / (4 * Real.pi) ≤ 2 / (2 * Real.pi)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [Real.pi_pos], one_pos⟩
    | ⟨1, _⟩ => ⟨1 / (3 * Real.pi), 3 * Real.pi / 8, 1, by positivity, by
        rw [Disk.radius_eq]
        change 1 / (3 * Real.pi) ≤ 2 / (2 * Real.pi)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith [Real.pi_pos], one_pos⟩
  sum_labelLen := by
    simp only [Fin.sum_univ_two]
    norm_num
  candMode := .locked {0, Real.pi / 2, Real.pi}
  orderMode := .free
  sizeMode := .uniform
  size_compat := fun _ i => by fin_cases i <;> rfl
  anchorMode := .uniformLocked (1 / 2) (by norm_num) (by norm_num)

/-- Counterexample instance 2 (`n = 2`, `C = {0, 2π / 3, 4π / 3}`): `K_{2, 3}` has injective
matchings, yet no pair of candidates is separated by `π`, so no valid non-overlapping `S_≡`
labeling exists. -/
noncomputable def matchingInfeasibleInstance : OrbitalInstance 2 where
  disk := ⟨0, 2, two_pos⟩
  features := matchingOverlapInstance.features
  sum_labelLen := matchingOverlapInstance.sum_labelLen
  candMode := .locked {0, 2 * Real.pi / 3, 4 * Real.pi / 3}
  orderMode := .free
  sizeMode := .uniform
  size_compat := matchingOverlapInstance.size_compat
  anchorMode := .uniformLocked (1 / 2) (by norm_num) (by norm_num)

/-- **Formalization Note (`paper.md:231`)**:
Under the Section 1 non-overlapping tiling requirement (`S_≡`, `∑ λ = C`), naive minimum-weight
bipartite matching in `K_{n, |C|}` fails when `|C| > n`:
1. On `matchingOverlapInstance` (`n = 2`, `C = {0, π / 2, π}`), the injective assignment
   `p₀ ↦ 0, p₁ ↦ π / 2` in `K_{2, 3}` has strictly smaller total leader length than EVERY valid
   non-overlapping orbital labeling (since `{0, π / 2}` cannot be realized by two unit labels of
   angular span `π`).
2. On `matchingInfeasibleInstance` (`n = 2`, `C = {0, 2π / 3, 4π / 3}`), `K_{2, 3}` admits
   injective matchings, yet NO valid orbital labeling exists. -/
theorem section_5_2_bipartite_matching_counterexample :
    (∃ f : Fin 2 → ℝ, Function.Injective f ∧
      (∀ i, f i ∈ ({0, Real.pi / 2, Real.pi} : Finset ℝ)) ∧
      (∀ L : RawLabeling matchingOverlapInstance, IsValidLabeling matchingOverlapInstance L →
        ∑ i : Fin 2, leaderLengthFn (matchingOverlapInstance.features i)
            (arcDist (matchingOverlapInstance.features i).angle (f i)) < L.totalLength)) ∧
    (∃ f : Fin 2 → ℝ, Function.Injective f ∧
      (∀ i, f i ∈ ({0, 2 * Real.pi / 3, 4 * Real.pi / 3} : Finset ℝ)) ∧
      ¬ ∃ L : RawLabeling matchingInfeasibleInstance,
        IsValidLabeling matchingInfeasibleInstance L) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have htwoPi : twoPi = 2 * Real.pi := rfl
  have h2pi_div2 : twoPi / (2 : ℝ) = Real.pi := by rw [htwoPi]; ring
  have harc_wrap : ∀ a b c : ℝ, wrapAngle b = c → arcDist a b = arcDist a c := by
    intro a b c hbc
    rw [arcDist_eq_min, arcDist_eq_min]
    congr 1
    · rw [ccwDist_eq_wrapAngle, ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_left, hbc]
    · rw [cwDist_eq_wrapAngle, cwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_right, hbc]
  constructor
  · -- Part 1: `f : 0 ↦ 0, 1 ↦ π/2` beats every valid labeling of `matchingOverlapInstance`.
    let f : Fin 2 → ℝ := fun i => if i = 0 then 0 else Real.pi / 2
    refine ⟨f, ?_, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · simp [f] at hab; linarith
      · simp [f] at hab
      · rfl
    · intro i; fin_cases i <;> simp [f]
    · intro L hval
      have hval_split := (isValidLabeling_iff _ L).mp hval
      have hcosa := (RawLabeling.satisfiesCOSA_iff L).mp hval_split.1
      have hcands : ∀ i : Fin 2, ∃ c ∈ ({0, Real.pi / 2, Real.pi} : Finset ℝ),
          wrapAngle (L.portAngle i) = wrapAngle c := hcosa.1
      have hρ : ∀ i : Fin 2, L.ratios i = 1 / 2 := hcosa.2.2
      -- Wrapped ports of `0` and `1` differ by `π (mod 2π)`.
      have hdiff_pi : ccwDist (L.portAngle 0) (L.portAngle 1) = Real.pi := by
        have h0 := L.portAngle_uniform rfl hρ (L.order.symm 0)
        have h1 := L.portAngle_uniform rfl hρ (L.order.symm 1)
        rw [Equiv.apply_symm_apply] at h0 h1
        have hne : L.order.symm 0 ≠ L.order.symm 1 := L.order.symm.injective.ne (by decide)
        have hcases : ((L.order.symm 0).val = 0 ∧ (L.order.symm 1).val = 1) ∨
            ((L.order.symm 0).val = 1 ∧ (L.order.symm 1).val = 0) := by
          have h0lt := (L.order.symm 0).isLt
          have h1lt := (L.order.symm 1).isLt
          have hne_v : (L.order.symm 0).val ≠ (L.order.symm 1).val := fun h => hne (Fin.ext h)
          omega
        rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ccwDist_eq_wrapAngle, h1, h0, ha, hb]
          simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add]
          rw [show (L.baseAngle + (1 + 1 / 2) * (twoPi / (2 : ℝ))) -
              (L.baseAngle + (1 / 2) * (twoPi / (2 : ℝ))) = Real.pi by rw [h2pi_div2]; ring,
            wrapAngle_eq_self hpi.le (by rw [htwoPi]; linarith)]
        · rw [ccwDist_eq_wrapAngle, h1, h0, ha, hb]
          simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add]
          rw [show (L.baseAngle + (1 / 2) * (twoPi / (2 : ℝ))) -
              (L.baseAngle + (1 + 1 / 2) * (twoPi / (2 : ℝ))) = Real.pi - twoPi by
                rw [htwoPi]; ring,
            wrapAngle_sub_twoPi, wrapAngle_eq_self hpi.le (by rw [htwoPi]; linarith)]
      -- Because `C = {0, π/2, π}`, the only pair separated by `π` is `{0, π}`, so
      -- `wrapAngle (L.portAngle 1) = 0 ∨ wrapAngle (L.portAngle 1) = π`.
      have hw0 : wrapAngle (0 : ℝ) = 0 := wrapAngle_zero
      have hwhalf : wrapAngle (Real.pi / 2) = Real.pi / 2 :=
        wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith)
      have hwpi : wrapAngle Real.pi = Real.pi :=
        wrapAngle_eq_self hpi.le (by rw [htwoPi]; linarith)
      have hp1_cases : wrapAngle (L.portAngle 1) = 0 ∨ wrapAngle (L.portAngle 1) = Real.pi := by
        rcases hcands 0 with ⟨c0, hc0, hw_0⟩
        rcases hcands 1 with ⟨c1, hc1, hw_1⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc0 hc1
        rw [ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_left,
          ← wrapAngle_sub_wrapAngle_right, hw_0, hw_1] at hdiff_pi
        rcases hc1 with rfl | rfl | rfl
        · left; rwa [hw0] at hw_1
        · exfalso
          rcases hc0 with rfl | rfl | rfl
          · rw [hwhalf, hw0, sub_zero, wrapAngle_eq_self (by positivity)
              (by rw [htwoPi]; linarith)] at hdiff_pi; linarith
          · rw [hwhalf, sub_self, wrapAngle_zero] at hdiff_pi; linarith
          · rw [hwhalf, hwpi, show Real.pi / 2 - Real.pi = 3 * Real.pi / 2 - twoPi by
              rw [htwoPi]; ring, wrapAngle_sub_twoPi,
              wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith)] at hdiff_pi
            linarith
        · right; rwa [hwpi] at hw_1
      -- Compare `arcDist (3π/8) (L.portAngle 1) ≥ 3π/8` vs `arcDist (3π/8) (π/2) = π/8`,
      -- and `arcDist (π/8) (L.portAngle 0) ≥ π/8 = arcDist (π/8) 0`!
      have harc0_f : arcDist (Real.pi / 8) 0 = Real.pi / 8 := by
        rw [arcDist_eq_min, ccwDist_eq_wrapAngle, cwDist_eq_wrapAngle,
          show 0 - Real.pi / 8 = 15 * Real.pi / 8 - twoPi by rw [htwoPi]; ring,
          sub_zero, wrapAngle_sub_twoPi,
          wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith),
          wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith),
          min_eq_right (by linarith)]
      have harc1_f : arcDist (3 * Real.pi / 8) (Real.pi / 2) = Real.pi / 8 := by
        rw [arcDist_eq_min, ccwDist_eq_wrapAngle, cwDist_eq_wrapAngle,
          show Real.pi / 2 - 3 * Real.pi / 8 = Real.pi / 8 by ring,
          show 3 * Real.pi / 8 - Real.pi / 2 = 15 * Real.pi / 8 - twoPi by rw [htwoPi]; ring,
          wrapAngle_sub_twoPi,
          wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith),
          wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith),
          min_eq_left (by linarith)]
      have harc0_ge : Real.pi / 8 ≤ arcDist (Real.pi / 8) (L.portAngle 0) := by
        -- `L.portAngle 0` is wrapped to `0` or `π` (since `L.portAngle 1` is `π` or `0`).
        have hp0_cases : wrapAngle (L.portAngle 0) = 0 ∨ wrapAngle (L.portAngle 0) = Real.pi := by
          rcases hcands 0 with ⟨c0, hc0, hw_0⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc0
          rcases hc0 with rfl | rfl | rfl
          · left; rwa [hw0] at hw_0
          · exfalso
            rw [ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_left,
              ← wrapAngle_sub_wrapAngle_right, hw_0, hwhalf] at hdiff_pi
            rcases hp1_cases with hp1 | hp1 <;> rw [hp1] at hdiff_pi
            · rw [show 0 - Real.pi / 2 = 3 * Real.pi / 2 - twoPi by rw [htwoPi]; ring,
                wrapAngle_sub_twoPi, wrapAngle_eq_self (by positivity)
                (by rw [htwoPi]; linarith)] at hdiff_pi; linarith
            · rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring,
                wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith)] at hdiff_pi
              linarith
          · right; rwa [hwpi] at hw_0
        rcases hp0_cases with hp0 | hp0
        · rw [harc_wrap _ _ _ hp0, harc0_f]
        · rw [harc_wrap _ _ _ hp0, arcDist_eq_min, ccwDist_eq_wrapAngle, cwDist_eq_wrapAngle,
            show Real.pi - Real.pi / 8 = 7 * Real.pi / 8 by ring,
            show Real.pi / 8 - Real.pi = 9 * Real.pi / 8 - twoPi by rw [htwoPi]; ring,
            wrapAngle_sub_twoPi,
            wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith),
            wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith)]
          exact le_min (by linarith) (by linarith)
      have harc1_gt : Real.pi / 8 < arcDist (3 * Real.pi / 8) (L.portAngle 1) := by
        rcases hp1_cases with hp1 | hp1
        · rw [harc_wrap _ _ _ hp1, arcDist_eq_min, ccwDist_eq_wrapAngle, cwDist_eq_wrapAngle,
            show 0 - 3 * Real.pi / 8 = 13 * Real.pi / 8 - twoPi by rw [htwoPi]; ring,
            sub_zero, wrapAngle_sub_twoPi,
            wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith),
            wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith)]
          exact lt_min (by linarith) (by linarith)
        · rw [harc_wrap _ _ _ hp1, arcDist_eq_min, ccwDist_eq_wrapAngle, cwDist_eq_wrapAngle,
            show Real.pi - 3 * Real.pi / 8 = 5 * Real.pi / 8 by ring,
            show 3 * Real.pi / 8 - Real.pi = 11 * Real.pi / 8 - twoPi by rw [htwoPi]; ring,
            wrapAngle_sub_twoPi,
            wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith),
            wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith)]
          exact lt_min (by linarith) (by linarith)
      have h0_le : leaderLengthFn (matchingOverlapInstance.features 0)
            (arcDist (matchingOverlapInstance.features 0).angle (f 0)) ≤
          (L.leader 0).length := by
        rw [Leader.length_eq, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
          RawLabeling.leader_dir, leaderLengthFn_eq, leaderLengthFn_eq]
        change _ + (1 / (4 * Real.pi)) * arcDist (Real.pi / 8) 0 ≤
          _ + (1 / (4 * Real.pi)) * directedAngle (L.dirs 0) (Real.pi / 8) (L.portAngle 0)
        rw [harc0_f]
        have hle := arcDist_le_directedAngle (L.dirs 0) (Real.pi / 8) (L.portAngle 0)
        have hr0 : 0 < 1 / (4 * Real.pi) := by positivity
        nlinarith
      have h1_lt : leaderLengthFn (matchingOverlapInstance.features 1)
            (arcDist (matchingOverlapInstance.features 1).angle (f 1)) <
          (L.leader 1).length := by
        rw [Leader.length_eq, Leader.orbitalAngle_eq, RawLabeling.leader_portAngle,
          RawLabeling.leader_dir, leaderLengthFn_eq, leaderLengthFn_eq]
        change _ + (1 / (3 * Real.pi)) * arcDist (3 * Real.pi / 8) (Real.pi / 2) <
          _ + (1 / (3 * Real.pi)) * directedAngle (L.dirs 1) (3 * Real.pi / 8) (L.portAngle 1)
        rw [harc1_f]
        have hle := arcDist_le_directedAngle (L.dirs 1) (3 * Real.pi / 8) (L.portAngle 1)
        have hr1 : 0 < 1 / (3 * Real.pi) := by positivity
        nlinarith
      rw [RawLabeling.totalLength_eq, Fin.sum_univ_two, Fin.sum_univ_two]
      linarith
  · -- Part 2: `matchingInfeasibleInstance` has injective `K_{2, 3}` matchings, no valid labeling.
    let f : Fin 2 → ℝ := fun i => if i = 0 then 0 else 2 * Real.pi / 3
    refine ⟨f, ?_, ?_, ?_⟩
    · intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · simp [f] at hab; linarith
      · simp [f] at hab
      · rfl
    · intro i; fin_cases i <;> simp [f]
    · rintro ⟨L, hval⟩
      have hval_split := (isValidLabeling_iff _ L).mp hval
      have hcosa := (RawLabeling.satisfiesCOSA_iff L).mp hval_split.1
      have hcands : ∀ i : Fin 2, ∃ c ∈ ({0, 2 * Real.pi / 3, 4 * Real.pi / 3} : Finset ℝ),
          wrapAngle (L.portAngle i) = wrapAngle c := hcosa.1
      have hρ : ∀ i : Fin 2, L.ratios i = 1 / 2 := hcosa.2.2
      have hdiff_pi : ccwDist (L.portAngle 0) (L.portAngle 1) = Real.pi := by
        have h0 := L.portAngle_uniform rfl hρ (L.order.symm 0)
        have h1 := L.portAngle_uniform rfl hρ (L.order.symm 1)
        rw [Equiv.apply_symm_apply] at h0 h1
        have hne : L.order.symm 0 ≠ L.order.symm 1 := L.order.symm.injective.ne (by decide)
        have hcases : ((L.order.symm 0).val = 0 ∧ (L.order.symm 1).val = 1) ∨
            ((L.order.symm 0).val = 1 ∧ (L.order.symm 1).val = 0) := by
          have h0lt := (L.order.symm 0).isLt
          have h1lt := (L.order.symm 1).isLt
          have hne_v : (L.order.symm 0).val ≠ (L.order.symm 1).val := fun h => hne (Fin.ext h)
          omega
        rcases hcases with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [ccwDist_eq_wrapAngle, h1, h0, ha, hb]
          simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add]
          rw [show (L.baseAngle + (1 + 1 / 2) * (twoPi / (2 : ℝ))) -
              (L.baseAngle + (1 / 2) * (twoPi / (2 : ℝ))) = Real.pi by rw [h2pi_div2]; ring,
            wrapAngle_eq_self hpi.le (by rw [htwoPi]; linarith)]
        · rw [ccwDist_eq_wrapAngle, h1, h0, ha, hb]
          simp only [Nat.cast_zero, Nat.cast_one, Nat.cast_ofNat, zero_add]
          rw [show (L.baseAngle + (1 / 2) * (twoPi / (2 : ℝ))) -
              (L.baseAngle + (1 + 1 / 2) * (twoPi / (2 : ℝ))) = Real.pi - twoPi by
                rw [htwoPi]; ring,
            wrapAngle_sub_twoPi, wrapAngle_eq_self hpi.le (by rw [htwoPi]; linarith)]
      rcases hcands 0 with ⟨c0, hc0, hw0⟩
      rcases hcands 1 with ⟨c1, hc1, hw1⟩
      rw [ccwDist_eq_wrapAngle, ← wrapAngle_sub_wrapAngle_left,
        ← wrapAngle_sub_wrapAngle_right, hw0, hw1] at hdiff_pi
      have w0 : wrapAngle (0 : ℝ) = 0 := wrapAngle_zero
      have w1 : wrapAngle (2 * Real.pi / 3) = 2 * Real.pi / 3 :=
        wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith)
      have w2 : wrapAngle (4 * Real.pi / 3) = 4 * Real.pi / 3 :=
        wrapAngle_eq_self (by positivity) (by rw [htwoPi]; linarith)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc0 hc1
      rcases hc0 with rfl | rfl | rfl <;> rcases hc1 with rfl | rfl | rfl <;>
        simp only [w0, w1, w2] at hdiff_pi
      · rw [sub_self, wrapAngle_zero] at hdiff_pi; linarith
      · rw [sub_zero, w1] at hdiff_pi; linarith
      · rw [sub_zero, w2] at hdiff_pi; linarith
      · rw [show 0 - 2 * Real.pi / 3 = 4 * Real.pi / 3 - twoPi by rw [htwoPi]; ring,
          wrapAngle_sub_twoPi, w2] at hdiff_pi; linarith
      · rw [sub_self, wrapAngle_zero] at hdiff_pi; linarith
      · rw [show 4 * Real.pi / 3 - 2 * Real.pi / 3 = 2 * Real.pi / 3 by ring, w1] at hdiff_pi
        linarith
      · rw [show 0 - 4 * Real.pi / 3 = 2 * Real.pi / 3 - twoPi by rw [htwoPi]; ring,
          wrapAngle_sub_twoPi, w1] at hdiff_pi; linarith
      · rw [show 2 * Real.pi / 3 - 4 * Real.pi / 3 = 4 * Real.pi / 3 - twoPi by rw [htwoPi]; ring,
          wrapAngle_sub_twoPi, w2] at hdiff_pi; linarith
      · rw [sub_self, wrapAngle_zero] at hdiff_pi; linarith

end Papers.arxiv_2403_19052
