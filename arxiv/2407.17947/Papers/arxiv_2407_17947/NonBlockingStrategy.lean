module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christoph Berkholz, Moritz Lichter, Harry
   Vinall-Smeeth, "Supercritical Size-Width Tree-Like Resolution Trade-Offs for Graph
   Isomorphism", arXiv:2407.17947, https://arxiv.org/abs/2407.17947. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2407_17947.VirtualCordon
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Non-Blocking Strategy: Lemma `lem:compressed-non-blocking-strategy`

This module proves **Lemma `lem:compressed-non-blocking-strategy`** (`arXiv:2407.17947`,
Section 6.1; de Rezende–Fleming–Janett–Nordström–Pang 2024) unconditionally under standard Lean
axioms: any non-`t`-critical set `W` of at most `k + t - 1` `gridComp P`-equivalence classes
admits a `gridComp P`-compressible end-to-end twisting avoiding all vertices of `W`.

## Main results

- `Papers.arxiv_2407_17947.compressed_non_blocking_strategy`
  (Lemma `lem:compressed-non-blocking-strategy`)
-/

public section

namespace Papers.arxiv_2407_17947

/-! ### Lemma `lem:compressed-non-blocking-strategy` -/

section NonBlockingStrategy

/-- Helper: XOR-fold of `decide (i = i₀)` over `Fin k` equals `true`. -/
theorem fold_xor_fin_eq_true {k : ℕ} (i₀ : Fin k) :
    (Finset.univ : Finset (Fin k)).fold xor false (fun i ↦ decide (i = i₀)) = true := by
  rw [← Finset.insert_erase (Finset.mem_univ i₀), Finset.fold_insert (Finset.notMem_erase _ _)]
  have hzero : ∀ s : Finset (Fin k), (∀ i ∈ s, decide (i = i₀) = false) →
      s.fold xor false (fun i ↦ decide (i = i₀)) = false := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a t hat ih =>
      rw [Finset.fold_insert hat, hs a (Finset.mem_insert_self _ _), Bool.false_xor]
      exact ih fun i hi ↦ hs i (Finset.mem_insert_of_mem hi)
  have hrest : (Finset.univ.erase i₀).fold xor false (fun i ↦ decide (i = i₀)) = false :=
    hzero _ fun i hi ↦ by simp [(Finset.mem_erase.1 hi).1]
  simp [hrest]

/-- Helper: along any `KingAdj` chain `K` starting at `a` and ending at `b`, the column distance
satisfies `|(b.2 : ℤ) - (a.2 : ℤ)| ≤ K.length - 1`. -/
private theorem kingWalk_col_diff_le {h w : ℕ} {K : List (Fin h × Fin w)}
    {a b : Fin h × Fin w} (hhd : K.head? = some a) (hlt : K.getLast? = some b)
    (hch : K.IsChain KingAdj) :
    ((b.2.val : ℤ) - (a.2.val : ℤ)) ≤ (K.length - 1 : ℕ) ∧
    ((a.2.val : ℤ) - (b.2.val : ℤ)) ≤ (K.length - 1 : ℕ) := by
  induction K generalizing a with
  | nil => simp at hhd
  | cons x rest ih =>
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases rest with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hlt
      subst hlt; simp
    | cons y tail =>
      have hstep := (List.isChain_cons_cons.1 hch).1
      have hch' := (List.isChain_cons_cons.1 hch).2
      have hlt' : (y :: tail).getLast? = some b := by simpa using hlt
      obtain ⟨h1, h2⟩ := ih rfl hlt' hch'
      have hcol := hstep.2.2
      simp only [List.length_cons] at h1 h2 ⊢
      omega

/-- Helper: in any `KingAdj` chain `K` starting at row `0` and ending at row `h - 1`, every row
`r : Fin h` is visited by at least one element of `K`. -/
theorem kingWalk_hits_every_row {h w : ℕ} (hh : 1 ≤ h) {K : List (Fin h × Fin w)}
    {cT cB : Fin w} (hhd : K.head? = some (⟨0, by omega⟩, cT))
    (hlt : K.getLast? = some (⟨h - 1, by omega⟩, cB)) (hch : K.IsChain KingAdj)
    (r : Fin h) : ∃ c : Fin w, (r, c) ∈ K := by
  have hgen : ∀ (L : List (Fin h × Fin w)) (a b : Fin h × Fin w),
      L.head? = some a → L.getLast? = some b → L.IsChain KingAdj →
      ∀ y : Fin h, a.1.val ≤ y.val → y.val ≤ b.1.val → ∃ c : Fin w, (y, c) ∈ L := by
    intro L
    induction L with
    | nil => intro _ _ h; simp at h
    | cons x rest ih =>
      intro a b hhd' hlt' hch' y hay hyb
      simp only [List.head?_cons, Option.some.injEq] at hhd'
      subst hhd'
      cases rest with
      | nil =>
        simp only [List.getLast?_singleton, Option.some.injEq] at hlt'
        subst hlt'
        have hxy : x.1 = y := Fin.ext (by omega)
        exact ⟨x.2, by rw [← hxy]; exact List.mem_cons_self⟩
      | cons z tail =>
        have hstep := (List.isChain_cons_cons.1 hch').1
        have hch'' := (List.isChain_cons_cons.1 hch').2
        have hlt'' : (z :: tail).getLast? = some b := by simpa using hlt'
        by_cases hxy : x.1.val = y.val
        · exact ⟨x.2, by rw [show y = x.1 from Fin.ext hxy.symm]; exact List.mem_cons_self⟩
        · have hrow := hstep.2.1
          have hzy : z.1.val ≤ y.val := by omega
          obtain ⟨c, hc⟩ := ih z b rfl hlt'' hch'' y hzy hyb
          exact ⟨c, List.mem_cons_of_mem _ hc⟩
  exact hgen K _ _ hhd hlt hch r (Nat.zero_le _) (by dsimp; have := r.isLt; omega)

/-- Iterated cyclic row shift stepping by `gap`. -/
private def iterRowShift {k : ℕ} (hk : 0 < k) (gap : Fin k → ℕ) (i₀ : Fin k) : ℕ → Fin k
  | 0 => i₀
  | n + 1 => rowShift hk (iterRowShift hk gap i₀ n) (gap (iterRowShift hk gap i₀ n))

/-- Cumulative gap sum along `iterRowShift`. -/
private def iterCumGap {k : ℕ} (hk : 0 < k) (gap : Fin k → ℕ) (i₀ : Fin k) : ℕ → ℕ
  | 0 => 0
  | n + 1 => iterCumGap hk gap i₀ n + gap (iterRowShift hk gap i₀ n)

private theorem iterRowShift_eq_rowShift_cumGap {k : ℕ} (hk : 0 < k) (gap : Fin k → ℕ)
    (i₀ : Fin k) :
    ∀ n, iterRowShift hk gap i₀ n = rowShift hk i₀ (iterCumGap hk gap i₀ n)
  | 0 => (rowShift_zero hk i₀).symm
  | n + 1 => by
    simp only [iterRowShift, iterCumGap]
    rw [iterRowShift_eq_rowShift_cumGap hk gap i₀ n, rowShift_add]

/-- Helper: integer divisibility implies `ℕ` residue equality. -/
private theorem nat_mod_eq_of_int_dvd {m a b : ℕ} (hm : 0 < m)
    (h : ((m : ℤ) ∣ (a : ℤ) - (b : ℤ))) : a % m = b % m := by
  obtain ⟨q, hq⟩ := h
  have hmod : ((a : ℤ) - (b : ℤ)) % (m : ℤ) = 0 := by rw [hq, Int.mul_emod_right]
  have ha : ((a % m : ℕ) : ℤ) = (a : ℤ) % (m : ℤ) := Int.natCast_emod a m
  have hb : ((b % m : ℕ) : ℤ) = (b : ℤ) % (m : ℤ) := Int.natCast_emod b m
  have h1 : (a : ℤ) % (m : ℤ) = (b : ℤ) % (m : ℤ) := by
    have ha1 := Int.emod_nonneg (a : ℤ) (by omega : (m : ℤ) ≠ 0)
    have ha2 := Int.emod_lt_of_pos (a : ℤ) (by omega : (0 : ℤ) < m)
    have hb1 := Int.emod_nonneg (b : ℤ) (by omega : (m : ℤ) ≠ 0)
    have hb2 := Int.emod_lt_of_pos (b : ℤ) (by omega : (0 : ℤ) < m)
    have hd := Int.emod_add_mul_ediv (a : ℤ) (m : ℤ)
    have hd' := Int.emod_add_mul_ediv (b : ℤ) (m : ℤ)
    have hdiff : (a : ℤ) % (m : ℤ) - (b : ℤ) % (m : ℤ) =
        (m : ℤ) * (q + (b : ℤ) / (m : ℤ) - (a : ℤ) / (m : ℤ)) := by linarith
    have hk0 : q + (b : ℤ) / (m : ℤ) - (a : ℤ) / (m : ℤ) = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · nlinarith
      · nlinarith
    rw [hk0, mul_zero] at hdiff
    linarith
  exact Int.ofNat.inj (ha.trans (h1.trans hb.symm))

/-- CRT assembly for `compressed_non_blocking_strategy`: given single-row cyclic block offsets
`Δ` with diameter `≤ k - 1` whose step differences satisfy all `4 * k` and shared-period
`P.p s` congruences, construct a `t`-virtual cordon `y` witnessing `IsTCritical P W`. -/
private theorem torusCordon_of_block_targets {k t : ℕ} (P : GridCompParams k t)
    (W : Finset (GridClass P))
    (hne : ∀ i : Fin k, (rowClasses P W i).Nonempty)
    (I₁ : Finset (Fin k))
    (hI₁_eq : ∀ r : Fin k, r ∈ I₁ ↔ (rowClasses P W r).card = 1)
    (gap : Fin k → ℕ)
    (hgap_pos : ∀ i ∈ I₁, 1 ≤ gap i)
    (hgap_min : ∀ i ∈ I₁, ∀ d : ℕ, 1 ≤ d → d < k →
      rowShift (by have := P.hk; omega) i d ∈ I₁ → gap i ≤ d)
    {m : ℕ} (hm2 : 2 ≤ m)
    (i₀ : Fin k) (seq : ℕ → Fin k) (cumGap : ℕ → ℕ)
    (hseq_mem : ∀ n, seq n ∈ I₁)
    (hseq_step : ∀ n, seq (n + 1) = rowShift (by have := P.hk; omega) (seq n) (gap (seq n)))
    (hseq_shift : ∀ n, seq n = rowShift (by have := P.hk; omega) i₀ (cumGap n))
    (hcum0 : cumGap 0 = 0)
    (hcum_strict : StrictMono cumGap)
    (hcum_lt : ∀ j < m, cumGap j < k)
    (hcum_m : cumGap m = k)
    (hseq_bij_I₁ : (Finset.univ : Finset (Fin m)).image (fun b : Fin m ↦ seq b.val) = I₁)
    (C_of : Fin m → GridClass P)
    (hC_of_spec : ∀ b : Fin m, rowClasses P W (seq b.val) = {C_of b})
    (Δ : Fin m → ℤ)
    (hΔ_zero : Δ ⟨0, by omega⟩ = 0)
    (hΔ_diam : ∀ b₁ b₂ : Fin m,
      Δ b₁ - Δ b₂ ≤ ((k - 1 : ℕ) : ℤ) ∧ Δ b₂ - Δ b₁ ≤ ((k - 1 : ℕ) : ℤ))
    (htarget_4k_step : ∀ b : Fin m,
      ((4 * k : ℕ) : ℤ) ∣
        ((classMod P (C_of ⟨(b.val + 1) % m, Nat.mod_lt _ (by omega)⟩) : ℤ) -
         Δ ⟨(b.val + 1) % m, Nat.mod_lt _ (by omega)⟩) -
        ((classMod P (C_of b) : ℤ) - Δ b))
    (htarget_ps_step : ∀ (b : Fin m) (s : Fin k),
      (∀ r : Fin (gap (seq b.val) + 1),
        P.p s ∣ P.rowPeriod (rowShift (by have := P.hk; omega) (seq b.val) r.val)) →
      ((P.p s : ℤ) ∣
        ((classMod P (C_of ⟨(b.val + 1) % m, Nat.mod_lt _ (by omega)⟩) : ℤ) -
         Δ ⟨(b.val + 1) % m, Nat.mod_lt _ (by omega)⟩) -
        ((classMod P (C_of b) : ℤ) - Δ b))) :
    IsTCritical P W := by
  have hk := P.hk
  have ht1 := P.ht1
  have htk := P.htk
  have hJ := P.fullPeriod_pos
  let target : Fin m → ℤ := fun b ↦ (classMod P (C_of b) : ℤ) - Δ b
  -- Step A: `target b` is constant mod `4 * k` across ALL `b : Fin m`.
  have htarget_4k : ∀ b : Fin m, ((4 * k : ℕ) : ℤ) ∣ target b - target ⟨0, by omega⟩ := by
    intro b
    obtain ⟨bv, hbv⟩ := b
    induction bv with
    | zero => simp
    | succ bv ih =>
      have hprev := ih (by omega)
      have hst := htarget_4k_step ⟨bv, by omega⟩
      have hfin : (⟨(bv + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨bv + 1, hbv⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hbv)
      rw [hfin] at hst
      have : target ⟨bv + 1, hbv⟩ - target ⟨0, by omega⟩ =
          (target ⟨bv + 1, hbv⟩ - target ⟨bv, by omega⟩) +
          (target ⟨bv, by omega⟩ - target ⟨0, by omega⟩) := by ring
      rw [this]
      exact dvd_add hst hprev
  -- Step B: for every `s : Fin k`, `target b` is constant mod `P.p s` across all `b` with
  -- `P.p s ∣ P.rowPeriod (seq b)`.
  have htarget_ps : ∀ s : Fin k, ∃ a_s : ℤ, ∀ b : Fin m,
      P.p s ∣ P.rowPeriod (seq b.val) → ((P.p s : ℤ) ∣ target b - a_s) := by
    intro s
    let a0 : Fin k := ⟨(s.val + k - t) % k, Nat.mod_lt _ (by omega)⟩
    have ha_dvd : ∀ u : ℕ, u ≤ t → P.p s ∣ P.rowPeriod (rowShift (by omega) a0 u) := by
      intro u hu
      rw [P.p_dvd_rowPeriod_iff]
      refine ⟨⟨t - u, by omega⟩, ?_⟩
      simp only [rowShift_val, a0, Nat.mod_add_mod]
      have : s.val + k - t + u + (t - u) = s.val + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]
    have ha_iff : ∀ r : Fin k, P.p s ∣ P.rowPeriod r ↔
        ∃ u ≤ t, rowShift (by omega) a0 u = r := by
      intro r
      rw [P.p_dvd_rowPeriod_iff]
      constructor
      · rintro ⟨v, hv⟩
        refine ⟨t - v.val, by omega, ?_⟩
        ext; simp only [rowShift_val, a0, Nat.mod_add_mod]
        have h1 : (r.val + v.val) % k = s.val := hv
        have h2 : (r.val + v.val + (k - v.val)) % k = (s.val + (k - v.val)) % k := by
          rw [Nat.add_mod, h1, Nat.add_mod_mod]
        have h3 : r.val + v.val + (k - v.val) = r.val + k := by omega
        have h4 : s.val + k - t + (t - v.val) = s.val + (k - v.val) := by omega
        rw [h4, ← h2, h3, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
      · rintro ⟨u, hu, rfl⟩
        exact (P.p_dvd_rowPeriod_iff s _).1 (ha_dvd u hu)
    have hstep_arc : ∀ (u₁ u₂ : ℕ), u₁ ≤ u₂ → u₂ ≤ t →
        ∀ (b₁ b₂ : Fin m),
        rowShift (by omega) a0 u₁ = seq b₁.val → rowShift (by omega) a0 u₂ = seq b₂.val →
        ((P.p s : ℤ) ∣ target b₂ - target b₁) := by
      intro u₁ u₂ hu₁₂ hu₂
      induction hd : u₂ - u₁ using Nat.strong_induction_on generalizing u₁ u₂ with
      | ind d ih =>
        intro b₁ b₂ hb₁ hb₂
        by_cases heq : u₁ = u₂
        · have hseq_eq : seq b₁.val = seq b₂.val := hb₁.symm.trans (heq ▸ hb₂)
          have hb_eq : b₁ = b₂ := by
            rw [hseq_shift b₁.val, hseq_shift b₂.val] at hseq_eq
            exact Fin.ext (hcum_strict.injective
              (rowShift_inj_of_lt (by omega) i₀ (hcum_lt b₁.val b₁.isLt)
                (hcum_lt b₂.val b₂.isLt) hseq_eq))
          subst hb_eq; simp
        · have hgap_le : gap (seq b₁.val) ≤ u₂ - u₁ := by
            have hmem : rowShift (by omega) (seq b₁.val) (u₂ - u₁) ∈ I₁ := by
              rw [← hb₁, rowShift_add, show u₁ + (u₂ - u₁) = u₂ by omega, hb₂]
              exact hseq_mem b₂.val
            exact hgap_min (seq b₁.val) (hseq_mem b₁.val) (u₂ - u₁) (by omega) (by omega) hmem
          let bMid : Fin m := ⟨(b₁.val + 1) % m, Nat.mod_lt _ (by omega)⟩
          have hstep1 : ((P.p s : ℤ) ∣ target bMid - target b₁) := by
            refine htarget_ps_step b₁ s fun r ↦ ?_
            have hr_eq : rowShift (by omega) (seq b₁.val) r.val =
                rowShift (by omega) a0 (u₁ + r.val) :=
              (congrArg (fun x ↦ rowShift (by omega) x r.val) hb₁.symm).trans
                (rowShift_add (by omega) a0 u₁ r.val)
            rw [hr_eq]
            exact ha_dvd (u₁ + r.val) (by have := r.isLt; omega)
          have hbMid_row : rowShift (by omega) a0 (u₁ + gap (seq b₁.val)) = seq bMid.val := by
            rw [← rowShift_add, hb₁, ← hseq_step b₁.val]
            dsimp [bMid]
            by_cases hlt : b₁.val + 1 < m
            · rw [Nat.mod_eq_of_lt hlt]
            · have hm_eq : b₁.val + 1 = m := by omega
              rw [hm_eq, Nat.mod_self, hseq_shift m, hcum_m, hseq_shift 0, hcum0]
              ext; simp [rowShift_val]
          have hrest : ((P.p s : ℤ) ∣ target b₂ - target bMid) :=
            ih (u₂ - (u₁ + gap (seq b₁.val))) (by have := hgap_pos _ (hseq_mem b₁.val); omega)
              (u₁ + gap (seq b₁.val)) u₂ (by omega) hu₂ rfl bMid b₂ hbMid_row hb₂
          have : target b₂ - target b₁ =
              (target b₂ - target bMid) + (target bMid - target b₁) := by
            ring
          rw [this]
          exact dvd_add hrest hstep1
    by_cases hex : ∃ b₀ : Fin m, P.p s ∣ P.rowPeriod (seq b₀.val)
    · obtain ⟨b₀, hb₀⟩ := hex
      obtain ⟨u₀, hu₀, hru₀⟩ := (ha_iff (seq b₀.val)).1 hb₀
      refine ⟨target b₀, fun b hb ↦ ?_⟩
      obtain ⟨u, hu, hru⟩ := (ha_iff (seq b.val)).1 hb
      rcases le_total u₀ u with h | h
      · exact hstep_arc u₀ u h hu b₀ b hru₀ hru
      · have := hstep_arc u u₀ h hu₀ b b₀ hru hru₀
        simpa [neg_sub] using dvd_neg.2 this
    · exact ⟨0, fun b hb ↦ absurd ⟨b, hb⟩ hex⟩
  -- Solve CRT for `x₀ : ℕ` matching `target ⟨0, _⟩` mod `4 * k` and `a_s` mod `P.p s`.
  let a_s : Fin k → ℤ := fun s ↦ Classical.choose (htarget_ps s)
  have ha_s_spec : ∀ s (b : Fin m), P.p s ∣ P.rowPeriod (seq b.val) →
      ((P.p s : ℤ) ∣ target b - a_s s) := fun s ↦ Classical.choose_spec (htarget_ps s)
  let modAll : Fin (k + 1) → ℕ := fun idx ↦
    if h : idx.val = 0 then 4 * k else P.p ⟨idx.val - 1, by omega⟩
  let remAll : Fin (k + 1) → ℕ := fun idx ↦
    if h : idx.val = 0 then
      (target ⟨0, by omega⟩ % ((4 * k : ℕ) : ℤ)).toNat
    else
      (a_s ⟨idx.val - 1, by omega⟩ % ((P.p ⟨idx.val - 1, by omega⟩ : ℕ) : ℤ)).toNat
  have hcop_all : ∀ i ∈ (Finset.univ : Finset (Fin (k + 1))),
      ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))), i ≠ j → Nat.Coprime (modAll i) (modAll j) := by
    intro i _ j _ hne
    dsimp [modAll]
    split_ifs with hi hj hj
    · exact absurd (Fin.ext (hi.trans hj.symm)) hne
    · exact P.hp_cop_f _
    · exact (P.hp_cop_f _).symm
    · exact P.hp_cop _ _ fun h ↦
        hne (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
  obtain ⟨x₀, hx₀⟩ := exists_crt_finset Finset.univ modAll remAll hcop_all
  let y : Fin k → ℕ := fun r ↦
    if hr : ∃ b : Fin m, seq b.val = r then
      ((x₀ % P.fullPeriod : ℤ) + (P.fullPeriod : ℤ) + Δ (Classical.choose hr)).toNat
    else
      x₀ % P.fullPeriod + P.fullPeriod
  have hΔ_small : ∀ b : Fin m, -((k - 1 : ℕ) : ℤ) ≤ Δ b ∧ Δ b ≤ ((k - 1 : ℕ) : ℤ) := by
    intro b
    have hd := hΔ_diam b ⟨0, by omega⟩
    rw [hΔ_zero] at hd; omega
  have hy_int : ∀ b : Fin m,
      (y (seq b.val) : ℤ) = (x₀ % P.fullPeriod : ℤ) + (P.fullPeriod : ℤ) + Δ b := by
    intro b
    have hex : ∃ b' : Fin m, seq b'.val = seq b.val := ⟨b, rfl⟩
    have hch : Classical.choose hex = b := by
      let b' : Fin m := Classical.choose hex
      have hseq_eq : seq b'.val = seq b.val := Classical.choose_spec hex
      rw [hseq_shift b'.val, hseq_shift b.val] at hseq_eq
      exact Fin.ext (hcum_strict.injective
        (rowShift_inj_of_lt (by omega) i₀ (hcum_lt b'.val b'.isLt)
          (hcum_lt b.val b.isLt) hseq_eq))
    have hnonneg : 0 ≤ (x₀ % P.fullPeriod : ℤ) + (P.fullPeriod : ℤ) + Δ b := by
      have h1 := (hΔ_small b).1
      have h2 : 4 * k ≤ P.fullPeriod := Nat.le_of_dvd hJ P.four_k_dvd_fullPeriod
      omega
    simp only [y, hex, ↓reduceDIte, hch, Int.toNat_of_nonneg hnonneg]
  refine ⟨y, hne, ?_, ?_⟩
  · intro r C hrC
    have hrI₁ : r ∈ I₁ := (hI₁_eq r).2 (by rw [hrC]; simp)
    have hr_img : r ∈ (Finset.univ : Finset (Fin m)).image (fun b : Fin m ↦ seq b.val) :=
      hseq_bij_I₁.symm ▸ hrI₁
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hr_img
    have hC_eq : C = C_of b :=
      Finset.singleton_injective (hrC.symm.trans (hC_of_spec b))
    subst hC_eq
    have h4k_mod : y (seq b.val) % (4 * k) = classMod P (C_of b) % (4 * k) := by
      apply nat_mod_eq_of_int_dvd (by omega)
      rw [hy_int b]
      have hx0_4k := hx₀ ⟨0, by omega⟩ (Finset.mem_univ _)
      simp only [modAll, remAll, ↓reduceDIte] at hx0_4k
      have hrem_lt : (target ⟨0, by omega⟩ % ((4 * k : ℕ) : ℤ)).toNat < 4 * k := by
        have h1 := Int.emod_nonneg (target ⟨0, by omega⟩) (by omega : ((4 * k : ℕ) : ℤ) ≠ 0)
        have h2 := Int.emod_lt_of_pos (target ⟨0, by omega⟩) (by omega : (0 : ℤ) < (4 * k : ℕ))
        omega
      rw [Nat.mod_eq_of_lt hrem_lt] at hx0_4k
      have hx0_int : ((4 * k : ℕ) : ℤ) ∣ (x₀ : ℤ) - target ⟨0, by omega⟩ := by
        apply Int.dvd_of_emod_eq_zero
        rw [Int.sub_emod, ← Int.natCast_emod, hx0_4k,
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), sub_self, Int.zero_emod]
      have hx0_modJ : ((4 * k : ℕ) : ℤ) ∣ (x₀ % P.fullPeriod : ℤ) - (x₀ : ℤ) := by
        apply Int.dvd_of_emod_eq_zero
        rw [Int.sub_emod, Int.emod_emod_of_dvd (x₀ : ℤ)
          (Int.natCast_dvd_natCast.2 P.four_k_dvd_fullPeriod), sub_self, Int.zero_emod]
      have hJ4k : ((4 * k : ℕ) : ℤ) ∣ (P.fullPeriod : ℤ) :=
        Int.natCast_dvd_natCast.2 P.four_k_dvd_fullPeriod
      have ht4k := htarget_4k b
      have heq : (x₀ % P.fullPeriod : ℤ) + (P.fullPeriod : ℤ) + Δ b -
          (classMod P (C_of b) : ℤ) =
          ((x₀ % P.fullPeriod : ℤ) - (x₀ : ℤ)) + (P.fullPeriod : ℤ) +
          ((x₀ : ℤ) - target ⟨0, by omega⟩) - (target b - target ⟨0, by omega⟩) := by
        dsimp [target]; ring
      rw [heq]
      exact dvd_sub (dvd_add (dvd_add hx0_modJ hJ4k) hx0_int) ht4k
    have hps_mod : ∀ u : Fin (t + 1),
        let s : Fin k := ⟨((seq b.val).val + u.val) % k, Nat.mod_lt _ (by omega)⟩
        y (seq b.val) % P.p s = classMod P (C_of b) % P.p s := by
      intro u s
      have hps_pos : 0 < P.p s := by have := P.hp_ge s; omega
      apply nat_mod_eq_of_int_dvd hps_pos
      rw [hy_int b]
      have hx0_s := hx₀ ⟨s.val + 1, by omega⟩ (Finset.mem_univ _)
      simp only [modAll, remAll, show (s.val + 1) ≠ 0 by omega, ↓reduceDIte,
        show (⟨s.val + 1 - 1, by omega⟩ : Fin k) = s from Fin.ext rfl] at hx0_s
      have hrem_lt : (a_s s % ((P.p s : ℕ) : ℤ)).toNat < P.p s := by
        have h1 := Int.emod_nonneg (a_s s) (by omega : ((P.p s : ℕ) : ℤ) ≠ 0)
        have h2 := Int.emod_lt_of_pos (a_s s) (by omega : (0 : ℤ) < (P.p s : ℕ))
        omega
      rw [Nat.mod_eq_of_lt hrem_lt] at hx0_s
      have hx0_int : ((P.p s : ℕ) : ℤ) ∣ (x₀ : ℤ) - a_s s := by
        apply Int.dvd_of_emod_eq_zero
        rw [Int.sub_emod, ← Int.natCast_emod, hx0_s,
          Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega)), sub_self, Int.zero_emod]
      have hx0_modJ : ((P.p s : ℕ) : ℤ) ∣ (x₀ % P.fullPeriod : ℤ) - (x₀ : ℤ) := by
        apply Int.dvd_of_emod_eq_zero
        rw [Int.sub_emod, Int.emod_emod_of_dvd (x₀ : ℤ)
          (Int.natCast_dvd_natCast.2 (P.p_dvd_fullPeriod s)), sub_self, Int.zero_emod]
      have hJs : ((P.p s : ℕ) : ℤ) ∣ (P.fullPeriod : ℤ) :=
        Int.natCast_dvd_natCast.2 (P.p_dvd_fullPeriod s)
      have hts := ha_s_spec s b (P.p_dvd_rowPeriod_of_shift (seq b.val) u)
      have heq : (x₀ % P.fullPeriod : ℤ) + (P.fullPeriod : ℤ) + Δ b -
          (classMod P (C_of b) : ℤ) =
          ((x₀ % P.fullPeriod : ℤ) - (x₀ : ℤ)) + (P.fullPeriod : ℤ) +
          ((x₀ : ℤ) - a_s s) - (target b - a_s s) := by
        dsimp [target]; ring
      rw [heq]
      exact dvd_sub (dvd_add (dvd_add hx0_modJ hJs) hx0_int) hts
    have hprod_mod :
        y (seq b.val) % (∏ u : Fin (t + 1),
          P.p ⟨((seq b.val).val + u.val) % k, Nat.mod_lt _ (by omega)⟩) =
        classMod P (C_of b) % (∏ u : Fin (t + 1),
          P.p ⟨((seq b.val).val + u.val) % k, Nat.mod_lt _ (by omega)⟩) := by
      apply mod_eq_prod_of_pairwise_coprime Finset.univ
        (fun u : Fin (t + 1) ↦ P.p ⟨((seq b.val).val + u.val) % k, Nat.mod_lt _ (by omega)⟩)
      · intro u₁ _ u₂ _ hne'
        apply P.hp_cop
        intro heq
        have hsh : rowShift (by omega) (seq b.val) u₁.val =
            rowShift (by omega) (seq b.val) u₂.val :=
          Fin.ext (by rw [rowShift_val, rowShift_val]; exact congrArg Fin.val heq)
        exact hne' (Fin.ext (rowShift_inj_of_lt (by omega) (seq b.val) (by omega) (by omega) hsh))
      · intro u _; exact hps_mod u
    have hcop_r : Nat.Coprime (4 * k)
        (∏ u : Fin (t + 1), P.p ⟨((seq b.val).val + u.val) % k, Nat.mod_lt _ (by omega)⟩) :=
      Nat.Coprime.prod_right fun _ _ ↦ P.hp_cop_f _
    have hfull_r : y (seq b.val) % P.rowPeriod (seq b.val) =
        classMod P (C_of b) % P.rowPeriod (seq b.val) := by
      rw [P.rowPeriod_eq]
      let Pprod := ∏ u : Fin (t + 1),
        P.p ⟨((seq b.val).val + u.val) % k, Nat.mod_lt _ (by omega)⟩
      have hpair : ∀ x₁ x₂ : ℕ, x₁ % (4 * k) = x₂ % (4 * k) →
          x₁ % Pprod = x₂ % Pprod → x₁ % (4 * k * Pprod) = x₂ % (4 * k * Pprod) := by
        intro x₁ x₂ h1 h2
        have hle : ∀ a b' : ℕ, b' ≤ a → a % (4 * k) = b' % (4 * k) →
            a % Pprod = b' % Pprod → a % (4 * k * Pprod) = b' % (4 * k * Pprod) := by
          intro a b' hba ha hb
          exact ((Nat.modEq_iff_dvd' hba).2
            (hcop_r.mul_dvd_of_dvd_of_dvd ((Nat.modEq_iff_dvd' hba).1 ha.symm)
              ((Nat.modEq_iff_dvd' hba).1 hb.symm))).symm
        rcases le_total x₂ x₁ with h | h
        · exact hle x₁ x₂ h h1 h2
        · exact (hle x₂ x₁ h h1.symm h2.symm).symm
      exact hpair _ _ h4k_mod hprod_mod
    have hlt_C : classMod P (C_of b) < P.rowPeriod (seq b.val) := by
      have hcr : classRow P (C_of b) = seq b.val := by
        have hmem : C_of b ∈ rowClasses P W (seq b.val) := by
          rw [hC_of_spec]; simp
        exact ((mem_rowClasses P).1 hmem).2
      rw [← hcr]; exact classMod_lt P _
    rwa [Nat.mod_eq_of_lt hlt_C] at hfull_r
  · intro r₁ r₂
    have hy_val : ∀ r : Fin k, ∃ b : Fin m,
        (y r : ℤ) = (x₀ % P.fullPeriod : ℤ) + (P.fullPeriod : ℤ) + Δ b := by
      intro r
      by_cases hr : ∃ b : Fin m, seq b.val = r
      · obtain ⟨b, rfl⟩ := hr; exact ⟨b, hy_int b⟩
      · refine ⟨⟨0, by omega⟩, ?_⟩
        simp only [y, hr, ↓reduceDIte, hΔ_zero, add_zero]
        push_cast; rfl
    obtain ⟨b₁, hy₁⟩ := hy_val r₁
    obtain ⟨b₂, hy₂⟩ := hy_val r₂
    have hd := hΔ_diam b₁ b₂
    rcases le_total (y r₁) (y r₂) with hle | hle
    · exact (torDist_le_sub hJ hle).trans (by omega)
    · rw [torDist_comm]; exact (torDist_le_sub hJ hle).trans (by omega)

/-- Prefix sums of zero-sum integer displacements bounded in magnitude by nonnegative weights
summing to at most `2 * D` have diameter at most `D`. -/
private theorem prefixSum_diam_le {m D B : ℕ} (δb : Fin m → ℤ) (len : Fin m → ℕ)
    (hsum0 : ∑ b : Fin m, δb b = 0)
    (habs : ∀ b : Fin m, δb b ≤ (len b : ℤ) ∧ -δb b ≤ (len b : ℤ))
    (hlen : ∑ b : Fin m, len b ≤ B) (hBD : B ≤ 2 * D) (b₁ b₂ : Fin m) :
    (∑ u ∈ Finset.univ.filter (fun x : Fin m ↦ x.val < b₁.val), δb u) -
      (∑ u ∈ Finset.univ.filter (fun x : Fin m ↦ x.val < b₂.val), δb u) ≤ (D : ℤ) ∧
    (∑ u ∈ Finset.univ.filter (fun x : Fin m ↦ x.val < b₂.val), δb u) -
      (∑ u ∈ Finset.univ.filter (fun x : Fin m ↦ x.val < b₁.val), δb u) ≤ (D : ℤ) := by
  let Δ : Fin m → ℤ := fun b ↦ ∑ u ∈ Finset.univ.filter (fun x : Fin m ↦ x.val < b.val), δb u
  change Δ b₁ - Δ b₂ ≤ (D : ℤ) ∧ Δ b₂ - Δ b₁ ≤ (D : ℤ)
  have hle : ∀ a b : Fin m, a.val ≤ b.val → Δ b - Δ a ≤ (D : ℤ) ∧ Δ a - Δ b ≤ (D : ℤ) := by
    intro a b hab
    let arc1 := Finset.univ.filter fun x : Fin m ↦ a.val ≤ x.val ∧ x.val < b.val
    let arc2 := Finset.univ \ arc1
    have harc1 : Δ b - Δ a = ∑ x ∈ arc1, δb x := by
      have hdisjA : Disjoint (Finset.univ.filter fun x : Fin m ↦ x.val < a.val) arc1 := by
        rw [Finset.disjoint_left]; intro x h1 h2
        simp only [arc1, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
      have hunion : (Finset.univ.filter fun x : Fin m ↦ x.val < a.val) ∪ arc1 =
          (Finset.univ.filter fun x : Fin m ↦ x.val < b.val) := by
        ext x; simp only [arc1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
        omega
      dsimp [Δ]; rw [← hunion, Finset.sum_union hdisjA]; ring
    have harc2 : Δ a - Δ b = ∑ x ∈ arc2, δb x := by
      have hsum_all : (∑ x ∈ arc1, δb x) + (∑ x ∈ arc2, δb x) = 0 := by
        rw [← Finset.sum_union Finset.disjoint_sdiff,
          Finset.union_sdiff_of_subset (Finset.subset_univ _)]
        exact hsum0
      linarith
    have hlen_sum : (∑ x ∈ arc1, len x) + (∑ x ∈ arc2, len x) ≤ B := by
      rw [← Finset.sum_union Finset.disjoint_sdiff,
        Finset.union_sdiff_of_subset (Finset.subset_univ _)]
      exact hlen
    have hb1 : Δ b - Δ a ≤ ((∑ x ∈ arc1, len x : ℕ) : ℤ) ∧
        Δ a - Δ b ≤ ((∑ x ∈ arc1, len x : ℕ) : ℤ) := by
      have ha1 : ∑ x ∈ arc1, δb x ≤ ∑ x ∈ arc1, (len x : ℤ) :=
        Finset.sum_le_sum fun x _ ↦ (habs x).1
      have ha2 : ∑ x ∈ arc1, (-δb x) ≤ ∑ x ∈ arc1, (len x : ℤ) :=
        Finset.sum_le_sum fun x _ ↦ (habs x).2
      rw [Finset.sum_neg_distrib] at ha2
      rw [← Nat.cast_sum] at ha1 ha2
      exact ⟨by linarith, by linarith⟩
    have hb2 : Δ a - Δ b ≤ ((∑ x ∈ arc2, len x : ℕ) : ℤ) ∧
        Δ b - Δ a ≤ ((∑ x ∈ arc2, len x : ℕ) : ℤ) := by
      have ha1 : ∑ x ∈ arc2, δb x ≤ ∑ x ∈ arc2, (len x : ℤ) :=
        Finset.sum_le_sum fun x _ ↦ (habs x).1
      have ha2 : ∑ x ∈ arc2, (-δb x) ≤ ∑ x ∈ arc2, (len x : ℤ) :=
        Finset.sum_le_sum fun x _ ↦ (habs x).2
      rw [Finset.sum_neg_distrib] at ha2
      rw [← Nat.cast_sum] at ha1 ha2
      exact ⟨by linarith, by linarith⟩
    omega
  rcases le_total b₁.val b₂.val with h | h
  · have := hle b₁ b₂ h; exact ⟨this.2, this.1⟩
  · exact hle b₂ b₁ h

/-- Given a rectangular walk across a `W`-free-origin block `(i, g, q, c₀)`, produce a compressible
twisting between `jL` and `jR` fixing every vertex of `W`. -/
private theorem twisting_of_block_rectWalk {k t : ℕ} (P : GridCompParams k t)
    (W : Finset (GridClass P))
    (jL jR : Fin P.totalLen) (hjL_pos : 0 < jL.val) (hjL_end : jL.val < P.fLen)
    (hjR_end : P.fLen + P.intLen ≤ jR.val) (hjR_lt : jR.val + 1 < P.totalLen)
    (hfreeL : ∀ r : Fin k, gridClass P ⟨r, jL⟩ ∉ W)
    (hfreeR : ∀ r : Fin k, gridClass P ⟨r, jR⟩ ∉ W)
    (i : Fin k) (g q c₀ : ℕ) (hg_lt : g < k) (hq3 : 3 ≤ q) (hc0_lt : c₀ < q)
    (hc0_free : ∀ C ∈ W, classMod P C % q ≠ c₀)
    (hq_dvd : ∀ r : Fin (g + 1), q ∣ P.rowPeriod (rowShift (by have := P.hk; omega) i r.val))
    (rL rR : Fin (g + 1)) (L : List (Fin (g + 1) × Fin (q - 1)))
    (hL : IsRectWalk
      (fun r j ↦ ∃ C ∈ rowClasses P W (rowShift (by have := P.hk; omega) i r.val),
        classMod P C % q = (c₀ + 1 + j.val) % q)
      L (rL, ⟨0, by omega⟩) (rR, ⟨q - 2, by omega⟩)) :
    ∃ T : Finset (GridPos k P.totalLen × GridPos k P.totalLen),
      IsCompressibleTwisting (cylGrid k P.totalLen) P.gridComp T ∧
      (∀ u v : GridPos k P.totalLen, (cylGrid k P.totalLen).Adj u v →
        (TwistsEdge T u v ↔
          s(u, v) = colCapEdge P.hk jL ∨ s(u, v) = colCapEdge P.hk jR)) ∧
      (∀ u : GridPos k P.totalLen, gridClass P u ∈ W → FixesVertex T u) := by
  have hk := P.hk
  obtain ⟨C, hC_rows, hC_avoid⟩ :=
    rectWalk_to_periodicCycle hk (by omega : 1 ≤ g + 1) (by omega : g + 1 ≤ k)
      hq3 i c₀ hc0_lt hL
  have hq_dvd_C : ∀ r : Fin k,
      (∃ z : ℤ, C.hEdge r z = true ∨ C.vEdge r z = true ∨
        C.vEdge (rowUp (by omega) r) z = true) → q ∣ P.rowPeriod r := by
    rintro r ⟨z, hz⟩
    obtain ⟨r', hr'⟩ := hC_rows r z hz
    have hfin : r = rowShift (by omega) i r'.val :=
      Fin.ext (hr'.trans (rowShift_val (by omega) i r'.val).symm)
    rw [hfin]
    exact hq_dvd r'
  obtain ⟨hComp, hTw, hout, hmid⟩ :=
    periodicCycle_to_twisting P C jL jR hjL_pos hjL_end hjR_end hjR_lt hq_dvd_C
  refine ⟨twistingOfPeriodicCycle C jL jR, hComp, hTw, fun u huW ↦ ?_⟩
  have hneL : u.col ≠ jL := fun hc ↦ hfreeL u.row (by rwa [← hc])
  have hneR : u.col ≠ jR := fun hc ↦ hfreeR u.row (by rwa [← hc])
  by_cases hrange : jL.val < u.col.val ∧ u.col.val < jR.val
  · rw [hmid u hrange.1 hrange.2]
    by_cases hrow_in : ∃ r' : Fin (g + 1), u.row = rowShift (by omega) i r'.val
    · obtain ⟨r', hr'⟩ := hrow_in
      have hqdvd : q ∣ P.rowPeriod u.row := hr' ▸ hq_dvd r'
      have hmod_u : u.col.val % q = classMod P (gridClass P u) % q := by
        rw [classMod_mk, Nat.mod_mod_of_dvd u.col.val hqdvd]
      have hne_c0 : u.col.val % q ≠ c₀ := by
        rw [hmod_u]; exact hc0_free _ huW
      let jval := (u.col.val % q + q - (c₀ + 1)) % q
      have hjval_lt : jval < q - 1 := by
        have hu_lt : u.col.val % q < q := Nat.mod_lt _ (by omega)
        dsimp [jval]
        by_cases hge : c₀ + 1 ≤ u.col.val % q
        · have heq : u.col.val % q + q - (c₀ + 1) = (u.col.val % q - (c₀ + 1)) + q := by omega
          rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
        · rw [Nat.mod_eq_of_lt (by omega)]; omega
      let j : Fin (q - 1) := ⟨jval, hjval_lt⟩
      have hj_mod : (c₀ + 1 + j.val) % q = u.col.val % q := by
        have hu_lt : u.col.val % q < q := Nat.mod_lt _ (by omega)
        dsimp [j, jval]
        rw [Nat.add_mod_mod]
        have heq : c₀ + 1 + (u.col.val % q + q - (c₀ + 1)) = u.col.val % q + q := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hu_lt]
      have hB : ∃ C' ∈ rowClasses P W (rowShift (by omega) i r'.val),
          classMod P C' % q = (c₀ + 1 + j.val) % q :=
        ⟨gridClass P u, (mem_rowClasses P).2 ⟨huW, by simp [hr']⟩, hmod_u.symm.trans hj_mod.symm⟩
      have hav := hC_avoid r' j hB
      have hrow_eq : (⟨(i.val + r'.val) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = u.row :=
        Fin.ext ((rowShift_val (by omega) i r'.val).symm.trans (congrArg Fin.val hr').symm)
      dsimp only at hav
      rw [hrow_eq] at hav
      have hpred_mod : (u.col.val - 1) % q = (c₀ + j.val) % q := by
        have hu_pos : 1 ≤ u.col.val := by omega
        have h1 : (c₀ + j.val + 1) % q = ((u.col.val - 1) + 1) % q := by
          have ha : c₀ + j.val + 1 = c₀ + 1 + j.val := by omega
          have hb : u.col.val - 1 + 1 = u.col.val := by omega
          rw [ha, hb, hj_mod]
        have h2 : (c₀ + j.val) % q < q := Nat.mod_lt _ (by omega)
        have h3 : (u.col.val - 1) % q < q := Nat.mod_lt _ (by omega)
        have h1' : ((c₀ + j.val) % q + 1) % q = ((u.col.val - 1) % q + 1) % q := by
          rwa [Nat.mod_add_mod, Nat.mod_add_mod]
        by_cases ha : (c₀ + j.val) % q + 1 < q <;> by_cases hb : (u.col.val - 1) % q + 1 < q
        · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at h1'; omega
        · have : (u.col.val - 1) % q + 1 = q := by omega
          rw [Nat.mod_eq_of_lt ha, this, Nat.mod_self] at h1'; omega
        · have : (c₀ + j.val) % q + 1 = q := by omega
          rw [this, Nat.mod_self, Nat.mod_eq_of_lt hb] at h1'; omega
        · omega
      have hcol_sub : ((u.col.val : ℤ) - 1) = ((u.col.val - 1 : ℕ) : ℤ) := by omega
      have hc_sub : (((c₀ + 1 + j.val : ℕ) : ℤ) - 1) = ((c₀ + j.val : ℕ) : ℤ) := by omega
      rw [hc_sub] at hav
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hcol_sub, C.hEdge_eq_of_mod_eq u.row hpred_mod]; exact hav.1
      · rw [C.hEdge_eq_of_mod_eq u.row hj_mod.symm]; exact hav.2.1
      · rw [C.vEdge_eq_of_mod_eq (rowUp (by omega) u.row) hj_mod.symm]; exact hav.2.2.1
      · rw [C.vEdge_eq_of_mod_eq u.row hj_mod.symm]; exact hav.2.2.2
    · have hnot_h : ∀ z : ℤ, C.hEdge u.row z = false := fun z ↦ by
        cases h : C.hEdge u.row z with
        | false => rfl
        | true =>
          obtain ⟨r', hr'⟩ := hC_rows u.row z (Or.inl h)
          exact absurd ⟨r', Fin.ext (hr'.trans (rowShift_val (by omega) i r'.val).symm)⟩ hrow_in
      have hnot_v1 : C.vEdge (rowUp (by omega) u.row) (u.col.val : ℤ) = false := by
        cases h : C.vEdge (rowUp (by omega) u.row) (u.col.val : ℤ) with
        | false => rfl
        | true =>
          obtain ⟨r', hr'⟩ := hC_rows u.row _ (Or.inr (Or.inr h))
          exact absurd ⟨r', Fin.ext (hr'.trans (rowShift_val (by omega) i r'.val).symm)⟩ hrow_in
      have hnot_v2 : C.vEdge u.row (u.col.val : ℤ) = false := by
        cases h : C.vEdge u.row (u.col.val : ℤ) with
        | false => rfl
        | true =>
          obtain ⟨r', hr'⟩ := hC_rows u.row _ (Or.inr (Or.inl h))
          exact absurd ⟨r', Fin.ext (hr'.trans (rowShift_val (by omega) i r'.val).symm)⟩ hrow_in
      exact ⟨hnot_h _, hnot_h _, hnot_v1, hnot_v2⟩
  · apply hout u
    have h1 : u.col.val ≠ jL.val := fun h ↦ hneL (Fin.ext h)
    have h2 : u.col.val ≠ jR.val := fun h ↦ hneR (Fin.ext h)
    omega

/-- **Lemma `lem:compressed-non-blocking-strategy`** (`arXiv:2407.17947`, Section 6.1;
de Rezende–Fleming–Janett–Nordström–Pang 2024):
let `W` be a set of at most `k + t - 1` `gridComp P`-equivalence classes which is NOT `t`-critical.
For any two `W`-free end columns `jL` (in the left end, `0 < jL < fLen`) and `jR` (in the right
end, `fLen + intLen ≤ jR < totalLen - 1`), there exists a `gridComp P`-compressible twisting `T`
twisting ONLY `colCapEdge P.hk jL` and `colCapEdge P.hk jR` and fixing every vertex in every class
of `W`. -/
theorem compressed_non_blocking_strategy {k t : ℕ} (P : GridCompParams k t)
    {W : Finset (GridClass P)} (hcard : W.card ≤ k + t - 1) (hncrit : ¬ IsTCritical P W)
    (jL jR : Fin P.totalLen)
    (hjL_pos : 0 < jL.val) (hjL_end : jL.val < P.fLen)
    (hjR_end : P.fLen + P.intLen ≤ jR.val) (hjR_lt : jR.val + 1 < P.totalLen)
    (hfreeL : ∀ i : Fin k, gridClass P ⟨i, jL⟩ ∉ W)
    (hfreeR : ∀ i : Fin k, gridClass P ⟨i, jR⟩ ∉ W) :
    ∃ T : Finset (GridPos k P.totalLen × GridPos k P.totalLen),
      IsCompressibleTwisting (cylGrid k P.totalLen) P.gridComp T ∧
      (∀ u v : GridPos k P.totalLen, (cylGrid k P.totalLen).Adj u v →
        (TwistsEdge T u v ↔
          s(u, v) = colCapEdge P.hk jL ∨ s(u, v) = colCapEdge P.hk jR)) ∧
      (∀ u : GridPos k P.totalLen, gridClass P u ∈ W → FixesVertex T u) := by
  classical
  have hk := P.hk
  have ht1 := P.ht1
  have htk := P.htk
  have hJ : 0 < P.fullPeriod := P.fullPeriod_pos
  -- Case 1: some row `r₀` is completely `W`-free → straight `1`-periodic cycle through row `r₀`!
  by_cases hempty : ∃ r₀ : Fin k, rowClasses P W r₀ = ∅
  · obtain ⟨r₀, hr₀⟩ := hempty
    let C : PeriodicCycle k 1 P.hk :=
      { hq := Nat.one_pos
        hEdge := fun i _ ↦ decide (i = r₀)
        vEdge := fun _ _ ↦ false
        hEdge_periodic := fun _ _ ↦ rfl
        vEdge_periodic := fun _ _ ↦ rfl
        even_deg := fun i _ ↦ by cases decide (i = r₀) <;> decide
        odd_cut := fold_xor_fin_eq_true r₀ }
    obtain ⟨hComp, hTw, hout, hmid⟩ :=
      periodicCycle_to_twisting P C jL jR hjL_pos hjL_end hjR_end hjR_lt (fun _ _ ↦ one_dvd _)
    refine ⟨twistingOfPeriodicCycle C jL jR, hComp, hTw, fun u huW ↦ ?_⟩
    have hneL : u.col ≠ jL := fun hc ↦ hfreeL u.row (by rwa [← hc])
    have hneR : u.col ≠ jR := fun hc ↦ hfreeR u.row (by rwa [← hc])
    by_cases hrange : jL.val < u.col.val ∧ u.col.val < jR.val
    · rw [hmid u hrange.1 hrange.2]
      have hrow_ne : u.row ≠ r₀ := by
        intro hrow
        have hmem : gridClass P u ∈ rowClasses P W r₀ :=
          (mem_rowClasses P).2 ⟨huW, by simp [hrow]⟩
        rw [hr₀] at hmem
        exact Finset.notMem_empty _ hmem
      simp [C, hrow_ne]
    · apply hout u
      have h1 : u.col.val ≠ jL.val := fun h ↦ hneL (Fin.ext h)
      have h2 : u.col.val ≠ jR.val := fun h ↦ hneR (Fin.ext h)
      omega
  -- Case 2: every row is nonempty!
  push Not at hempty
  have hne : ∀ i : Fin k, (rowClasses P W i).Nonempty := hempty
  let I₁ : Finset (Fin k) := Finset.univ.filter fun i ↦ (rowClasses P W i).card = 1
  let I₂ : Finset (Fin k) := Finset.univ.filter fun i ↦ 2 ≤ (rowClasses P W i).card
  have hpart : ∀ i : Fin k, i ∈ I₁ ∨ i ∈ I₂ := fun i ↦ by
    have hpos : 1 ≤ (rowClasses P W i).card := Finset.card_pos.2 (hne i)
    simp only [I₁, I₂, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  have hdisj : Disjoint I₁ I₂ := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [I₁, I₂, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hI₂_le : I₂.card ≤ t - 1 := by
    have hsum : k + I₂.card ≤ ∑ i : Fin k, (rowClasses P W i).card := by
      have hterm : ∀ i : Fin k, (1 + if i ∈ I₂ then 1 else 0) ≤ (rowClasses P W i).card := by
        intro i
        have hpos : 1 ≤ (rowClasses P W i).card := Finset.card_pos.2 (hne i)
        by_cases hi : i ∈ I₂
        · simp only [hi, ↓reduceIte]; exact (Finset.mem_filter.1 hi).2
        · simp only [hi, ↓reduceIte]; omega
      calc k + I₂.card
          = (∑ _i : Fin k, 1) + (∑ i : Fin k, if i ∈ I₂ then 1 else 0) := by
            simp [Finset.sum_ite_mem]
        _ = ∑ i : Fin k, (1 + if i ∈ I₂ then 1 else 0) := (Finset.sum_add_distrib).symm
        _ ≤ ∑ i : Fin k, (rowClasses P W i).card := Finset.sum_le_sum fun i _ ↦ hterm i
    rw [sum_card_rowClasses] at hsum; omega
  have hI₁_card : I₁.card + I₂.card = k := by
    have hu : I₁ ∪ I₂ = Finset.univ := by ext i; simp [hpart i]
    rw [← Finset.card_union_of_disjoint hdisj, hu, Finset.card_univ, Fintype.card_fin]
  have hI₁_ge2 : 2 ≤ I₁.card := by omega
  -- For each `i ∈ I₁`, define `gap i` = smallest `d ∈ [1, k - 1]` with `rowShift i d ∈ I₁`.
  have hgap_ex : ∀ i ∈ I₁, ∃ d : ℕ, 1 ≤ d ∧ d < k ∧ rowShift (by omega) i d ∈ I₁ := by
    intro i hi
    have hne' : (I₁.erase i).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hi]; omega
    obtain ⟨j, hj⟩ := hne'
    obtain ⟨hji, hjI₁⟩ := Finset.mem_erase.1 hj
    let d := (j.val + k - i.val) % k
    have hd_lt : d < k := Nat.mod_lt _ (by omega)
    have hshift : rowShift (by omega) i d = j := by
      ext
      simp only [rowShift_val, d]
      rw [Nat.add_mod_mod]
      have : i.val + (j.val + k - i.val) = j.val + k := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
    have hd_pos : 1 ≤ d := by
      by_contra h0
      have hd0 : d = 0 := by omega
      rw [hd0, rowShift_zero] at hshift
      exact hji hshift.symm
    exact ⟨d, hd_pos, hd_lt, hshift ▸ hjI₁⟩
  let gap : Fin k → ℕ := fun i ↦
    if hi : i ∈ I₁ then Nat.find (hgap_ex i hi) else 1
  have hgap_spec : ∀ i (hi : i ∈ I₁),
      1 ≤ gap i ∧ gap i < k ∧ rowShift (by omega) i (gap i) ∈ I₁ ∧
      (∀ u, 1 ≤ u → u < gap i → rowShift (by omega) i u ∈ I₂) := by
    intro i hi
    have hs := Nat.find_spec (hgap_ex i hi)
    have hdef : gap i = Nat.find (hgap_ex i hi) := by simp only [gap, hi, ↓reduceDIte]
    refine ⟨hdef ▸ hs.1, hdef ▸ hs.2.1, hdef ▸ hs.2.2, fun u hu1 hult ↦ ?_⟩
    have hnot : rowShift (by omega) i u ∉ I₁ := fun hmem ↦
      Nat.find_min (hgap_ex i hi) (hdef ▸ hult) ⟨hu1, by omega, hmem⟩
    exact (hpart _).resolve_left hnot
  have hgap_le_t : ∀ i ∈ I₁, gap i ≤ t := by
    intro i hi
    have hs := hgap_spec i hi
    let img := (Finset.Ioo 0 (gap i)).image fun u ↦ rowShift (by omega) i u
    have hsub : img ⊆ I₂ := by
      intro r hr
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hr
      rw [Finset.mem_Ioo] at hu
      exact hs.2.2.2 u (by omega) hu.2
    have hinj : Set.InjOn (fun u ↦ rowShift (by omega) i u) ↑(Finset.Ioo 0 (gap i)) := by
      intro a ha b hb heq
      rw [Finset.mem_coe, Finset.mem_Ioo] at ha hb
      exact rowShift_inj_of_lt (by omega) i (by omega) (by omega) heq
    have hcard_img : img.card = gap i - 1 := by
      rw [Finset.card_image_of_injOn hinj, Nat.card_Ioo]; omega
    have := Finset.card_le_card hsub
    omega
  -- Block common modulus `q_b i := 4 * k * ∏ s ∈ S_b i, P.p s` for each `i ∈ I₁`.
  let S_b : Fin k → Finset (Fin k) := fun i ↦
    Finset.univ.filter fun s ↦ ∀ r : Fin (gap i +
      1), P.p s ∣ P.rowPeriod (rowShift (by omega) i r.val)
  let q_b : Fin k → ℕ := fun i ↦ 4 * k * ∏ s ∈ S_b i, P.p s
  have hq_ge : ∀ i, 4 * k ≤ q_b i := fun i ↦ by
    have h1 : 1 ≤ ∏ s ∈ S_b i, P.p s := Finset.one_le_prod fun s _ ↦ by
      have := P.hp_ge s; omega
    calc 4 * k = 4 * k * 1 := by ring
      _ ≤ 4 * k * ∏ s ∈ S_b i, P.p s := Nat.mul_le_mul_left _ h1
  have hq_dvd_row : ∀ i (r : Fin (gap i +
    1)), q_b i ∣ P.rowPeriod (rowShift (by omega) i r.val) := by
    intro i r
    have hprod : (∏ s ∈ S_b i, P.p s) ∣ P.rowPeriod (rowShift (by omega) i r.val) :=
      prod_dvd_of_pairwise_coprime (S_b i) P.p _
        (fun a _ b _ hne ↦ P.hp_cop a b hne)
        (fun s hs ↦ (Finset.mem_filter.1 hs).2 r)
    have hcop : Nat.Coprime (4 * k) (∏ s ∈ S_b i, P.p s) :=
      Nat.Coprime.prod_right fun s _ ↦ P.hp_cop_f s
    exact hcop.mul_dvd_of_dvd_of_dvd (P.four_k_dvd_rowPeriod _) hprod
  -- Choose a `W`-free column `c₀ i < q_b i` for each `i ∈ I₁`.
  have hc₀_ex : ∀ i : Fin k, ∃ c : ℕ, c < q_b i ∧ ∀ C ∈ W, classMod P C % q_b i ≠ c := by
    intro i
    let used := W.image fun C ↦ classMod P C % q_b i
    have hcard_u : used.card < q_b i := by
      have h1 : used.card ≤ W.card := Finset.card_image_le
      have h2 := hq_ge i
      omega
    have hne' : (Finset.range (q_b i) \ used).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.1 hemp)
      rw [Finset.card_range] at this; omega
    obtain ⟨c, hc⟩ := hne'
    obtain ⟨hcr, hcu⟩ := Finset.mem_sdiff.1 hc
    refine ⟨c, Finset.mem_range.1 hcr, fun C hCW heq ↦ hcu (Finset.mem_image.2 ⟨C, hCW, heq⟩)⟩
  let c₀ : Fin k → ℕ := fun i ↦ Classical.choose (hc₀_ex i)
  have hc₀_spec : ∀ i : Fin k, c₀ i < q_b i ∧ ∀ C ∈ W, classMod P C % q_b i ≠ c₀ i :=
    fun i ↦ Classical.choose_spec (hc₀_ex i)
  -- Block blocked predicate `B_blk i r j`:
  let B_blk : ∀ i : Fin k, Fin (gap i + 1) → Fin (q_b i - 1) → Prop := fun i r j ↦
    ∃ C ∈ rowClasses P W (rowShift (by omega) i r.val),
      classMod P C % q_b i = (c₀ i + 1 + j.val) % q_b i
  -- Check if ANY `i ∈ I₁` admits a `RectWalk` across `Fin (gap i + 1) × Fin (q_b i - 1)`!
  by_cases hwalk_ex : ∃ i ∈ I₁, ∃ rL rR L,
      IsRectWalk (B_blk i) L (rL, ⟨0, by have := hq_ge i; omega⟩)
        (rR, ⟨q_b i - 2, by have := hq_ge i; omega⟩)
  · obtain ⟨i, hiI₁, rL, rR, L, hL⟩ := hwalk_ex
    have hgap_s := hgap_spec i hiI₁
    exact twisting_of_block_rectWalk P W jL jR hjL_pos hjL_end hjR_end hjR_lt hfreeL hfreeR
      i (gap i) (q_b i) (c₀ i) hgap_s.2.1 (by have := hq_ge i; omega)
      (hc₀_spec i).1 (hc₀_spec i).2 (hq_dvd_row i) rL rR L hL
  -- Otherwise EVERY `i ∈ I₁` gives a `Nodup` `IsKingWalk` → derive contradiction with `hncrit`!
  exfalso
  push Not at hwalk_ex
  have hking_ex : ∀ i ∈ I₁, ∃ cT cB K,
      IsKingWalk (B_blk i) K (⟨0, by omega⟩, cT) (⟨gap i, by omega⟩, cB) := by
    intro i hi
    have hq3 : 1 ≤ q_b i - 1 := by have := hq_ge i; omega
    rcases rect_path_or_king_walk (by omega : 1 ≤ gap i + 1) hq3 (B_blk i) with
      ⟨rL, rR, L, hL⟩ | ⟨cT, cB, K, hK⟩
    · exfalso
      have hq_i := hq_ge i
      have heq1 : (⟨q_b i - 1 - 1, by omega⟩ : Fin (q_b i - 1)) = ⟨q_b i - 2, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [heq1] at hL
      exact hwalk_ex i hi rL rR L hL
    · have heq2 : (⟨gap i + 1 - 1, by omega⟩ : Fin (gap i + 1)) = ⟨gap i, by omega⟩ :=
        Fin.ext rfl
      rw [heq2] at hK
      exact ⟨cT, cB, K, hK⟩
  -- Unique class `C_of i` in `rowClasses P W i` for `i ∈ I₁`.
  have hC1_ex : ∀ i ∈ I₁, ∃ C : GridClass P, rowClasses P W i = {C} := fun i hi ↦
    Finset.card_eq_one.1 (Finset.mem_filter.1 hi).2
  let C_of : ∀ i : Fin k, i ∈ I₁ → GridClass P := fun i hi ↦ Classical.choose (hC1_ex i hi)
  have hC_of_spec : ∀ i (hi : i ∈ I₁), rowClasses P W i = {C_of i hi} :=
    fun i hi ↦ Classical.choose_spec (hC1_ex i hi)
  -- Extract `cT_of, cB_of, K_of` and `δ_of i = (cB_of - cT_of : ℤ)` for each `i ∈ I₁`.
  let cT_of : ∀ i : Fin k, i ∈ I₁ → Fin (q_b i - 1) := fun i hi ↦ Classical.choose (hking_ex i hi)
  let cB_of : ∀ i : Fin k, i ∈ I₁ → Fin (q_b i - 1) :=
    fun i hi ↦ Classical.choose (Classical.choose_spec (hking_ex i hi))
  let K_of : ∀ i : Fin k, i ∈ I₁ → List (Fin (gap i + 1) × Fin (q_b i - 1)) :=
    fun i hi ↦ Classical.choose (Classical.choose_spec (Classical.choose_spec (hking_ex i hi)))
  have hK_spec : ∀ i (hi : i ∈ I₁),
      IsKingWalk (B_blk i) (K_of i hi) (⟨0, by omega⟩, cT_of i hi) (⟨gap i, by omega⟩,
        cB_of i hi) :=
    fun i hi ↦ Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (hking_ex i hi)))
  let δ_of : ∀ i : Fin k, i ∈ I₁ → ℤ := fun i hi ↦
    ((cB_of i hi).val : ℤ) - ((cT_of i hi).val : ℤ)
  -- Bound `|δ_of i| ≤ (K_of i hi).length - 1 ≤ 1 + ∑_{u ∈ Ioo 0 (gap i)} |rowClasses (rowShift i
  -- u)|`!
  have hK_len_le : ∀ i (hi : i ∈ I₁),
      (K_of i hi).length ≤ 2 + ∑ u ∈ Finset.Ioo 0 (gap i),
        (rowClasses P W (rowShift (by omega) i u)).card := by
    intro i hi
    have hK := hK_spec i hi
    have hgs := hgap_spec i hi
    -- Every `(r, j) ∈ K_of i hi` maps injectively into `Σ r : Fin (gap i + 1), rowClasses ...`!
    let fib (r : Fin (gap i + 1)) := rowClasses P W (rowShift (by omega) i r.val)
    have hcard_K : (K_of i hi).length ≤ ∑ r : Fin (gap i + 1), (fib r).card := by
      have hsub_tot : (K_of i hi).toFinset.card ≤ (Finset.univ.sigma fib).card := by
        -- Map `(r, j) ∈ (K_of i hi).toFinset` to `⟨r, C⟩` where `C ∈ fib r` witnesses `B_blk i r
        -- j`!
        let f : (Fin (gap i + 1) × Fin (q_b i - 1)) → (Σ r : Fin (gap i + 1), GridClass P) :=
          fun p ↦
            if hp : B_blk i p.1 p.2 then ⟨p.1, Classical.choose hp⟩
            else ⟨p.1, C_of i hi⟩
        have hmaps : Set.MapsTo f ↑(K_of i hi).toFinset ↑(Finset.univ.sigma fib) := by
          intro p hp
          have hpK : p ∈ K_of i hi := List.mem_toFinset.1 (Finset.mem_coe.1 hp)
          have hBp : B_blk i p.1 p.2 := hK.2.2.2.1 p hpK
          simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, true_and, f, hBp,
            ↓reduceDIte]
          exact (Classical.choose_spec hBp).1
        have hinj : Set.InjOn f ↑(K_of i hi).toFinset := by
          intro p₁ hp₁ p₂ hp₂ heq
          have hBp₁ : B_blk i p₁.1 p₁.2 :=
            hK.2.2.2.1 p₁ (List.mem_toFinset.1 (Finset.mem_coe.1 hp₁))
          have hBp₂ : B_blk i p₂.1 p₂.2 :=
            hK.2.2.2.1 p₂ (List.mem_toFinset.1 (Finset.mem_coe.1 hp₂))
          simp only [f, hBp₁, hBp₂, ↓reduceDIte] at heq
          have hr_eq : p₁.1 = p₂.1 := congrArg Sigma.fst heq
          have hC_eq : Classical.choose hBp₁ = Classical.choose hBp₂ := by
            rcases p₁ with ⟨r₁, j₁⟩; rcases p₂ with ⟨r₂, j₂⟩
            dsimp at hr_eq; subst hr_eq; exact eq_of_heq (Sigma.mk.inj heq).2
          have hm1 := (Classical.choose_spec hBp₁).2
          have hm2 := (Classical.choose_spec hBp₂).2
          rw [hC_eq] at hm1
          have hmod_eq : (c₀ i + 1 + p₁.2.val) % q_b i = (c₀ i + 1 + p₂.2.val) % q_b i :=
            hm1.symm.trans hm2
          have hj1 : p₁.2.val < q_b i := by have := p₁.2.isLt; omega
          have hj2 : p₂.2.val < q_b i := by have := p₂.2.isLt; omega
          have hj_eq : p₁.2 = p₂.2 := by
            have hqpos : 0 < q_b i := by have := hq_ge i; omega
            have h1 := rowShift_inj_of_lt hqpos ⟨(c₀ i + 1) % q_b i, Nat.mod_lt _ hqpos⟩ hj1 hj2
              (Fin.ext (by simp only [rowShift_val, Nat.mod_add_mod]; exact hmod_eq))
            exact Fin.ext h1
          exact Prod.ext hr_eq hj_eq
        calc (K_of i hi).toFinset.card
            = ((K_of i hi).toFinset.image f).card := (Finset.card_image_of_injOn hinj).symm
          _ ≤ (Finset.univ.sigma fib).card :=
            Finset.card_le_card (Finset.image_subset_iff.2 fun p hp ↦
                hmaps hp)
      rw [List.toFinset_card_of_nodup hK.1, Finset.card_sigma] at hsub_tot
      exact hsub_tot
    -- Split `∑ r : Fin (gap i + 1), (fib r).card` into `r = 0`, `r = gap i`, and `Ioo 0 (gap i)`!
    have hsplit : ∑ r : Fin (gap i + 1), (fib r).card =
        (fib ⟨0, by omega⟩).card + (fib ⟨gap i, by omega⟩).card +
        ∑ u ∈ Finset.Ioo 0 (gap i), (rowClasses P W (rowShift (by omega) i u)).card := by
      have h0_ne : (⟨0, by omega⟩ : Fin (gap i + 1)) ≠ ⟨gap i, by omega⟩ := fun h ↦ by
        have := congrArg Fin.val h; dsimp at this; omega
      have hsum_fin : ∑ r : Fin (gap i + 1), (fib r).card =
          ∑ u ∈ Finset.range (gap i + 1), (rowClasses P W (rowShift (by omega) i u)).card := by
        rw [Fin.sum_univ_eq_sum_range (fun u ↦ (rowClasses P W (rowShift (by omega) i u)).card)]
      rw [hsum_fin, Finset.sum_range_succ]
      have hrange_pos : Finset.range (gap i) = insert 0 (Finset.Ioo 0 (gap i)) := by
        ext u; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ioo]; omega
      rw [hrange_pos, Finset.sum_insert (by simp)]
      dsimp [fib]; ring
    have hc0 : (fib ⟨0, by omega⟩).card = 1 := by
      dsimp [fib]; rw [rowShift_zero]; exact (Finset.mem_filter.1 hi).2
    have hclast : (fib ⟨gap i, by omega⟩).card = 1 := by
      dsimp [fib]; exact (Finset.mem_filter.1 hgs.2.2.1).2
    omega
  -- Congruence of `δ_of i` mod `q_b i`:
  have hδ_cong : ∀ i (hi : i ∈ I₁),
      ((q_b i : ℤ) ∣
        ((classMod P (C_of (rowShift (by omega) i (gap i)) (hgap_spec i hi).2.2.1) : ℤ) -
         (classMod P (C_of i hi) : ℤ) - δ_of i hi)) := by
    intro i hi
    have hK := hK_spec i hi
    have hgs := hgap_spec i hi
    have hB0 : B_blk i ⟨0, by omega⟩ (cT_of i hi) :=
      hK.2.2.2.1 _ (List.mem_of_head? hK.2.1)
    have hB1 : B_blk i ⟨gap i, by omega⟩ (cB_of i hi) :=
      hK.2.2.2.1 _ (List.mem_of_getLast? hK.2.2.1)
    obtain ⟨C₀, hC₀_mem, hC₀_mod⟩ := hB0
    obtain ⟨C₁, hC₁_mem, hC₁_mod⟩ := hB1
    rw [rowShift_zero, hC_of_spec i hi, Finset.mem_singleton] at hC₀_mem
    rw [hC_of_spec _ hgs.2.2.1, Finset.mem_singleton] at hC₁_mem
    subst hC₀_mem; subst hC₁_mem
    have hq_pos : 0 < q_b i := by have := hq_ge i; omega
    have hm0 : ((classMod P (C_of i hi) : ℤ) - ((c₀ i + 1 +
      (cT_of i hi).val : ℕ) : ℤ)) % (q_b i : ℤ) = 0 := by
      rw [Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod, hC₀_mod, sub_self, Int.zero_emod]
    have hm1 : ((classMod P (C_of (rowShift (by omega) i (gap i)) hgs.2.2.1) : ℤ) -
        ((c₀ i + 1 + (cB_of i hi).val : ℕ) : ℤ)) % (q_b i : ℤ) = 0 := by
      rw [Int.sub_emod, ← Int.natCast_emod, ← Int.natCast_emod, hC₁_mod, sub_self, Int.zero_emod]
    obtain ⟨q₀, hq₀⟩ := Int.dvd_of_emod_eq_zero hm0
    obtain ⟨q₁, hq₁⟩ := Int.dvd_of_emod_eq_zero hm1
    refine ⟨q₁ - q₀, ?_⟩
    dsimp [δ_of]
    push_cast at hq₀ hq₁
    linarith
  -- Enumerate `I₁` cyclically starting from an arbitrary `i₀ ∈ I₁`!
  obtain ⟨i₀, hi₀⟩ := Finset.card_pos.1 (by omega : 0 < I₁.card)
  let seq : ℕ → Fin k := iterRowShift (by omega) gap i₀
  have hseq_mem : ∀ n, seq n ∈ I₁ := by
    intro n; induction n with
    | zero => exact hi₀
    | succ n ih => exact (hgap_spec _ ih).2.2.1
  let cumGap : ℕ → ℕ := iterCumGap (by omega) gap i₀
  have hseq_shift : ∀ n, seq n = rowShift (by omega) i₀ (cumGap n) :=
    iterRowShift_eq_rowShift_cumGap (by omega) gap i₀
  -- Every `d < cumGap n` with `rowShift i₀ d ∈ I₁` equals `cumGap j` for some `j < n`!
  have hcum_cov : ∀ n d, d < cumGap n → rowShift (by omega) i₀ d ∈ I₁ →
      ∃ j < n, cumGap j = d := by
    intro n
    induction n with
    | zero => intro d hd; exact absurd hd (Nat.not_lt_zero _)
    | succ n ih =>
      intro d hd hmem
      change d < cumGap n + gap (seq n) at hd
      by_cases hlt : d < cumGap n
      · obtain ⟨j, hj, rfl⟩ := ih d hlt hmem
        exact ⟨j, by omega, rfl⟩
      · by_cases heq : d = cumGap n
        · exact ⟨n, Nat.lt_succ_self n, heq.symm⟩
        · exfalso
          have hu1 : 1 ≤ d - cumGap n := by omega
          have hult : d - cumGap n < gap (seq n) := by omega
          have hI₂ := (hgap_spec (seq n) (hseq_mem n)).2.2.2 (d - cumGap n) hu1 hult
          have hrow : rowShift (by omega) (seq n) (d - cumGap n) = rowShift (by omega) i₀ d := by
            rw [hseq_shift n, rowShift_add, show cumGap n + (d - cumGap n) = d by omega]
          rw [hrow] at hI₂
          exact Finset.disjoint_left.1 hdisj hmem hI₂
  have hcum_strict : StrictMono cumGap := strictMono_nat_of_lt_succ fun n ↦ by
    change cumGap n < cumGap n + gap (seq n)
    have := (hgap_spec (seq n) (hseq_mem n)).1; omega
  -- `cumGap (I₁.card) = k`, and `seq` bijects `Fin (I₁.card)` with `I₁`!
  let m := I₁.card
  have hcum_lt : ∀ j < m, cumGap j < k := by
    intro j hj
    by_contra hge
    push Not at hge
    -- Every `r ∈ I₁` has `r = rowShift i₀ d` for some `d < k ≤ cumGap j`, so `I₁ ⊆ {seq 0, ..., seq
    -- (j-1)}`!
    have hsub : I₁ ⊆ (Finset.range j).image seq := by
      intro r hr
      let d := (r.val + k - i₀.val) % k
      have hd : d < k := Nat.mod_lt _ (by omega)
      have hrow : rowShift (by omega) i₀ d = r := by
        ext; simp only [rowShift_val, d]; rw [Nat.add_mod_mod]
        have : i₀.val + (r.val + k - i₀.val) = r.val + k := by omega
        rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt r.isLt]
      obtain ⟨u, hu, hu_eq⟩ := hcum_cov j d (by omega) (hrow.symm ▸ hr)
      exact Finset.mem_image.2 ⟨u, Finset.mem_range.2 hu, (hseq_shift u).trans (hu_eq ▸ hrow)⟩
    have := Finset.card_le_card hsub
    have hle : ((Finset.range j).image seq).card ≤ j :=
      Finset.card_image_le.trans (by simp)
    omega
  have hcum_m : cumGap m = k := by
    have hge : k ≤ cumGap m := by
      by_contra hlt
      push Not at hlt
      -- Then `seq 0, ..., seq m` are `m + 1` distinct elements of `I₁`!
      have hinj : Set.InjOn seq ↑(Finset.range (m + 1)) := by
        intro a ha b hb heq
        rw [Finset.mem_coe, Finset.mem_range] at ha hb
        have hca : cumGap a < k := by
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 ha) with h | rfl
          · exact hcum_lt a h
          · exact hlt
        have hcb : cumGap b < k := by
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 hb) with h | rfl
          · exact hcum_lt b h
          · exact hlt
        rw [hseq_shift a, hseq_shift b] at heq
        exact hcum_strict.injective (rowShift_inj_of_lt (by omega) i₀ hca hcb heq)
      have hsub : (Finset.range (m + 1)).image seq ⊆ I₁ := by
        intro r hr; obtain ⟨a, _, rfl⟩ := Finset.mem_image.1 hr; exact hseq_mem a
      have h1 := Finset.card_le_card hsub
      rw [Finset.card_image_of_injOn hinj, Finset.card_range] at h1
      omega
    have hle : cumGap m ≤ k := by
      by_contra hgt
      push Not at hgt
      have hlt_prev : cumGap (m - 1) < k := hcum_lt (m - 1) (by omega)
      have hm1 : m = (m - 1) + 1 := by omega
      have hrow_k : rowShift (by omega) i₀ k = i₀ := by
        ext; simp [rowShift_val, Nat.mod_eq_of_lt i₀.isLt]
      obtain ⟨j, hj, hj_eq⟩ := hcum_cov m k (by omega) (by rw [hrow_k]; exact hi₀)
      have := hcum_lt j hj
      omega
    omega
  have hseq_bij_I₁ : (Finset.univ : Finset (Fin m)).image (fun b : Fin m ↦ seq b.val) = I₁ := by
    apply Finset.eq_of_subset_of_card_le
    · intro r hr; obtain ⟨b, _, rfl⟩ := Finset.mem_image.1 hr; exact hseq_mem b.val
    · rw [Finset.card_image_of_injective]
      · simp [m]
      · intro a b hab
        dsimp only at hab
        rw [hseq_shift a.val, hseq_shift b.val] at hab
        exact Fin.ext (hcum_strict.injective
          (rowShift_inj_of_lt (by omega) i₀ (hcum_lt a.val a.isLt) (hcum_lt b.val b.isLt) hab))
  -- Every `r ∈ I₂` belongs to `rowShift (seq b) u` for a UNIQUE `(b : Fin m, u ∈ Ioo 0 (gap (seq
  -- b)))`!
  have hsum_K_bound : ∑ b : Fin m, ((K_of (seq b.val) (hseq_mem b.val)).length - 1) ≤ W.card := by
    have hstep1 : ∑ b : Fin m, ((K_of (seq b.val) (hseq_mem b.val)).length - 1) ≤
        m + ∑ b : Fin m, ∑ u ∈ Finset.Ioo 0 (gap (seq b.val)),
          (rowClasses P W (rowShift (by omega) (seq b.val) u)).card := by
      calc ∑ b : Fin m, ((K_of (seq b.val) (hseq_mem b.val)).length - 1)
          ≤ ∑ b : Fin m, (1 + ∑ u ∈ Finset.Ioo 0 (gap (seq b.val)),
              (rowClasses P W (rowShift (by omega) (seq b.val) u)).card) :=
            Finset.sum_le_sum fun b _ ↦ by have := hK_len_le (seq b.val) (hseq_mem b.val); omega
        _ = (∑ _b : Fin m, 1) + ∑ b : Fin m, ∑ u ∈ Finset.Ioo 0 (gap (seq b.val)),
              (rowClasses P W (rowShift (by omega) (seq b.val) u)).card :=
            Finset.sum_add_distrib
        _ = m + _ := by simp
    -- Biject `Σ b : Fin m, Ioo 0 (gap (seq b))` into `I₂` via `⟨b, u⟩ ↦ rowShift (seq b) u`!
    let S := (Finset.univ : Finset (Fin m)).sigma fun b ↦ Finset.Ioo 0 (gap (seq b.val))
    let g : (Σ _b : Fin m, ℕ) → Fin k := fun p ↦ rowShift (by omega) (seq p.1.val) p.2
    have hg_maps : ∀ p ∈ S, g p ∈ I₂ := by
      rintro ⟨b, u⟩ hp
      simp only [S, Finset.mem_sigma, Finset.mem_univ, true_and, Finset.mem_Ioo] at hp
      exact (hgap_spec (seq b.val) (hseq_mem b.val)).2.2.2 u (by omega) hp.2
    have hg_inj : Set.InjOn g ↑S := by
      rintro ⟨b₁, u₁⟩ h₁ ⟨b₂, u₂⟩ h₂ heq
      simp only [Finset.mem_coe, S, Finset.mem_sigma, Finset.mem_univ, true_and,
        Finset.mem_Ioo] at h₁ h₂
      have h1_lt : cumGap b₁.val + u₁ < k := by
        have : cumGap b₁.val + gap (seq b₁.val) = cumGap (b₁.val + 1) := rfl
        have hle : cumGap (b₁.val + 1) ≤ cumGap m :=
          hcum_strict.monotone (show b₁.val + 1 ≤ m by have := b₁.isLt; omega)
        omega
      have h2_lt : cumGap b₂.val + u₂ < k := by
        have : cumGap b₂.val + gap (seq b₂.val) = cumGap (b₂.val + 1) := rfl
        have hle : cumGap (b₂.val + 1) ≤ cumGap m :=
          hcum_strict.monotone (show b₂.val + 1 ≤ m by have := b₂.isLt; omega)
        omega
      dsimp [g] at heq
      rw [hseq_shift b₁.val, hseq_shift b₂.val, rowShift_add, rowShift_add] at heq
      have hsum_eq : cumGap b₁.val + u₁ = cumGap b₂.val + u₂ :=
        rowShift_inj_of_lt (by omega) i₀ h1_lt h2_lt heq
      have hb_eq : b₁ = b₂ := by
        by_contra hne_b
        rcases lt_or_gt_of_ne (fun h ↦ hne_b (Fin.ext h)) with hlt | hgt
        · have hle1 : cumGap (b₁.val + 1) ≤ cumGap b₂.val :=
            hcum_strict.monotone (show b₁.val + 1 ≤ b₂.val by omega)
          have : cumGap b₁.val + gap (seq b₁.val) = cumGap (b₁.val + 1) := rfl
          omega
        · have hle2 : cumGap (b₂.val + 1) ≤ cumGap b₁.val :=
            hcum_strict.monotone (show b₂.val + 1 ≤ b₁.val by omega)
          have : cumGap b₂.val + gap (seq b₂.val) = cumGap (b₂.val + 1) := rfl
          omega
      subst hb_eq
      exact Sigma.ext rfl (heq_of_eq (Nat.add_left_cancel hsum_eq))
    have hsum_I₂ : ∑ b : Fin m, ∑ u ∈ Finset.Ioo 0 (gap (seq b.val)),
          (rowClasses P W (rowShift (by omega) (seq b.val) u)).card ≤
        ∑ r ∈ I₂, (rowClasses P W r).card := by
      have hsum_sig : ∑ b : Fin m, ∑ u ∈ Finset.Ioo 0 (gap (seq b.val)),
          (rowClasses P W (rowShift (by omega) (seq b.val) u)).card =
          ∑ p ∈ S, (rowClasses P W (g p)).card :=
        (Finset.sum_sigma (Finset.univ : Finset (Fin m))
          (fun b ↦ Finset.Ioo 0 (gap (seq b.val)))
          (fun p ↦ (rowClasses P W (g p)).card)).symm
      rw [hsum_sig]
      have hsub : S.image g ⊆ I₂ := Finset.image_subset_iff.2 hg_maps
      calc ∑ p ∈ S, (rowClasses P W (g p)).card
          = ∑ r ∈ S.image g, (rowClasses P W r).card :=
            (Finset.sum_image (f := fun r ↦ (rowClasses P W r).card)
              (fun a ha b hb h ↦ hg_inj ha hb h)).symm
        _ ≤ ∑ r ∈ I₂, (rowClasses P W r).card :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ Nat.zero_le _
    have hsum_W : m + ∑ r ∈ I₂, (rowClasses P W r).card = W.card := by
      have hm_eq : m = ∑ r ∈ I₁, (rowClasses P W r).card := by
        calc m = ∑ _r ∈ I₁, 1 := by simp [m]
          _ = ∑ r ∈ I₁, (rowClasses P W r).card :=
            Finset.sum_congr rfl fun r hr ↦ ((Finset.mem_filter.1 hr).2).symm
      rw [hm_eq, ← Finset.sum_union hdisj,
        show I₁ ∪ I₂ = Finset.univ by ext r; simp [hpart r], sum_card_rowClasses]
    omega
  -- Prove `∑ b : Fin m, δ_of (seq b) = 0`!
  let δb : Fin m → ℤ := fun b ↦ δ_of (seq b.val) (hseq_mem b.val)
  have hδb_abs : ∀ b : Fin m,
      δb b ≤ ((K_of (seq b.val) (hseq_mem b.val)).length - 1 : ℕ) ∧
      -δb b ≤ ((K_of (seq b.val) (hseq_mem b.val)).length - 1 : ℕ) := by
    intro b
    have hK := hK_spec (seq b.val) (hseq_mem b.val)
    have hcd := kingWalk_col_diff_le hK.2.1 hK.2.2.1 hK.2.2.2.2
    dsimp [δb, δ_of] at hcd ⊢; omega
  have hsum_δ_bound : (∑ b : Fin m, δb b) ≤ (W.card : ℤ) ∧
      -(∑ b : Fin m, δb b) ≤ (W.card : ℤ) := by
    have h1 : (∑ b : Fin m, δb b) ≤
        ∑ b : Fin m, (((K_of (seq b.val) (hseq_mem b.val)).length - 1 : ℕ) : ℤ) :=
      Finset.sum_le_sum fun b _ ↦ (hδb_abs b).1
    have h2 : (∑ b : Fin m, (-δb b)) ≤
        ∑ b : Fin m, (((K_of (seq b.val) (hseq_mem b.val)).length - 1 : ℕ) : ℤ) :=
      Finset.sum_le_sum fun b _ ↦ (hδb_abs b).2
    rw [Finset.sum_neg_distrib] at h2
    have hcast : (∑ b : Fin m, (((K_of (seq b.val) (hseq_mem b.val)).length - 1 : ℕ) : ℤ)) =
        ((∑ b : Fin m, ((K_of (seq b.val) (hseq_mem b.val)).length - 1) : ℕ) : ℤ) :=
      (Nat.cast_sum _ _).symm
    rw [hcast] at h1 h2
    exact ⟨h1.trans (by exact_mod_cast hsum_K_bound), h2.trans (by exact_mod_cast hsum_K_bound)⟩
  have hsum_δ_4k : ((4 * k : ℕ) : ℤ) ∣ ∑ b : Fin m, δb b := by
    have hmod_step : ∀ b : Fin m,
        ((4 * k : ℕ) : ℤ) ∣
          ((classMod P (C_of (seq (b.val + 1)) (hseq_mem (b.val + 1))) : ℤ) -
           (classMod P (C_of (seq b.val) (hseq_mem b.val)) : ℤ) - δb b) := by
      intro b
      have h4k_q : (4 * k : ℕ) ∣ q_b (seq b.val) := dvd_mul_right _ _
      exact (Int.natCast_dvd_natCast.2 h4k_q).trans (hδ_cong (seq b.val) (hseq_mem b.val))
    have hsum_dvd : ((4 * k : ℕ) : ℤ) ∣
        ∑ b : Fin m, ((classMod P (C_of (seq (b.val + 1)) (hseq_mem (b.val + 1))) : ℤ) -
          (classMod P (C_of (seq b.val) (hseq_mem b.val)) : ℤ) - δb b) :=
      Finset.dvd_sum fun b _ ↦ hmod_step b
    have htele : ∑ b : Fin m,
        ((classMod P (C_of (seq (b.val + 1)) (hseq_mem (b.val + 1))) : ℤ) -
         (classMod P (C_of (seq b.val) (hseq_mem b.val)) : ℤ)) = 0 := by
      rw [Fin.sum_univ_eq_sum_range (fun u ↦
        (classMod P (C_of (seq (u + 1)) (hseq_mem (u + 1))) : ℤ) -
        (classMod P (C_of (seq u) (hseq_mem u)) : ℤ))]
      rw [Finset.sum_range_sub (fun u ↦ (classMod P (C_of (seq u) (hseq_mem u)) : ℤ))]
      have hseq_m : seq m = seq 0 := by
        rw [hseq_shift m, hcum_m, hseq_shift 0]
        ext; simp [rowShift_val, cumGap, iterCumGap]
      have hC_eq : C_of (seq m) (hseq_mem m) = C_of (seq 0) (hseq_mem 0) :=
        Finset.singleton_injective
          ((hC_of_spec (seq m) (hseq_mem m)).symm.trans
            ((congrArg (rowClasses P W) hseq_m).trans (hC_of_spec (seq 0) (hseq_mem 0))))
      rw [hC_eq, sub_self]
    rw [Finset.sum_sub_distrib, htele, zero_sub] at hsum_dvd
    exact dvd_neg.1 hsum_dvd
  have hsum_δ_zero : ∑ b : Fin m, δb b = 0 := by
    obtain ⟨q, hq⟩ := hsum_δ_4k
    have hW_lt : (W.card : ℤ) < ((4 * k : ℕ) : ℤ) := by omega
    have h1 := hsum_δ_bound.1
    have h2 := hsum_δ_bound.2
    have hq0 : q = 0 := by
      by_contra hne_q
      rcases lt_or_gt_of_ne hne_q with hlt | hgt <;> nlinarith
    rw [hq, hq0, mul_zero]
  -- Define prefix offsets `Δ : Fin m → ℤ` and verify `|Δ b₁ - Δ b₂| ≤ k - 1`!
  let Δ : Fin m → ℤ := fun b ↦ ∑ u ∈ Finset.univ.filter (fun x : Fin m ↦ x.val < b.val), δb u
  have hΔ_zero : Δ ⟨0, by omega⟩ = 0 := by
    have hem : (Finset.univ.filter fun x : Fin m ↦ x.val < 0) = ∅ := by ext x; simp
    dsimp [Δ]; rw [hem]; simp
  have hΔ_step : ∀ b : Fin m, (hb : b.val + 1 < m) →
      Δ ⟨b.val + 1, hb⟩ - Δ b = δb b := by
    intro b hb
    have hset : (Finset.univ.filter fun x : Fin m ↦ x.val < b.val + 1) =
        insert b (Finset.univ.filter fun x : Fin m ↦ x.val < b.val) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      omega
    dsimp [Δ]
    rw [hset, Finset.sum_insert (by simp)]
    ring
  have hΔ_wrap : ∀ b : Fin m, (hb : b.val + 1 = m) → Δ ⟨0, by omega⟩ - Δ b = δb b := by
    intro b hb
    have hset : (Finset.univ : Finset (Fin m)) =
        insert b (Finset.univ.filter fun x : Fin m ↦ x.val < b.val) := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and,
        Fin.ext_iff, true_iff]
      omega
    have htot := hsum_δ_zero
    rw [hset, Finset.sum_insert (by simp)] at htot
    dsimp [Δ] at hΔ_zero ⊢; linarith
  have hΔ_diam : ∀ b₁ b₂ : Fin m,
      Δ b₁ - Δ b₂ ≤ ((k - 1 : ℕ) : ℤ) ∧ Δ b₂ - Δ b₁ ≤ ((k - 1 : ℕ) : ℤ) :=
    prefixSum_diam_le δb (fun b ↦ (K_of (seq b.val) (hseq_mem b.val)).length - 1)
      hsum_δ_zero hδb_abs hsum_K_bound (by omega)
  -- CRT consistency: for every step `b : Fin m`, define `target b := classMod P (C_of (seq b)) - Δ
  -- b`.
  let target : Fin m → ℤ := fun b ↦ (classMod P (C_of (seq b.val) (hseq_mem b.val)) : ℤ) - Δ b
  have htarget_step : ∀ b : Fin m,
      ((q_b (seq b.val) : ℤ) ∣ target ⟨(b.val + 1) % m, Nat.mod_lt _ (by omega)⟩ - target b) := by
    intro b
    have hc := hδ_cong (seq b.val) (hseq_mem b.val)
    by_cases hlt : b.val + 1 < m
    · have hfin : (⟨(b.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨b.val + 1, hlt⟩ :=
        Fin.ext (Nat.mod_eq_of_lt hlt)
      rw [hfin]
      have hsub : target ⟨b.val + 1, hlt⟩ - target b =
          (classMod P (C_of (seq (b.val + 1)) (hseq_mem (b.val + 1))) : ℤ) -
          (classMod P (C_of (seq b.val) (hseq_mem b.val)) : ℤ) - δb b := by
        dsimp [target]; linarith [hΔ_step b hlt]
      rw [hsub]; exact hc
    · have heq : b.val + 1 = m := by omega
      have hfin : (⟨(b.val + 1) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = ⟨0, by omega⟩ :=
        Fin.ext (by dsimp only; rw [heq, Nat.mod_self])
      rw [hfin]
      have hseq_m : seq (b.val + 1) = seq 0 := by
        rw [heq, hseq_shift m, hcum_m, hseq_shift 0]
        ext; simp [rowShift_val, cumGap, iterCumGap]
      have hC_eq : C_of (seq (b.val + 1)) (hseq_mem (b.val + 1)) = C_of (seq 0) (hseq_mem 0) :=
        Finset.singleton_injective
          ((hC_of_spec (seq (b.val + 1)) (hseq_mem (b.val + 1))).symm.trans
            ((congrArg (rowClasses P W) hseq_m).trans (hC_of_spec (seq 0) (hseq_mem 0))))
      have hsub : target ⟨0, by omega⟩ - target b =
          (classMod P (C_of (seq (b.val + 1)) (hseq_mem (b.val + 1))) : ℤ) -
          (classMod P (C_of (seq b.val) (hseq_mem b.val)) : ℤ) - δb b := by
        dsimp [target]; rw [hC_eq]; linarith [hΔ_wrap b heq]
      rw [hsub]; exact hc
  -- Assemble the `t`-virtual cordon via `torusCordon_of_block_targets` (contradicting `hncrit`).
  apply hncrit
  refine torusCordon_of_block_targets P W hne I₁
    (fun r ↦ by simp [I₁])
    gap (fun i hi ↦ (hgap_spec i hi).1)
    (fun i hi d hd1 hdk hmem ↦ by
      have hs_find : gap i = Nat.find (hgap_ex i hi) := by simp only [gap, hi, ↓reduceDIte]
      rw [hs_find]
      exact Nat.find_min' _ ⟨hd1, hdk, hmem⟩)
    hI₁_ge2 i₀ seq cumGap hseq_mem (fun _ ↦ rfl) hseq_shift rfl hcum_strict hcum_lt hcum_m
    hseq_bij_I₁ (fun b ↦ C_of (seq b.val) (hseq_mem b.val))
    (fun b ↦ hC_of_spec (seq b.val) (hseq_mem b.val)) Δ hΔ_zero hΔ_diam
    (fun b ↦ (Int.natCast_dvd_natCast.2 (dvd_mul_right (4 * k) _)).trans (htarget_step b))
    (fun b s hs ↦ ?_)
  have hs_in : s ∈ S_b (seq b.val) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hs⟩
  have hps_q : P.p s ∣ q_b (seq b.val) :=
    dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hs_in) _
  exact (Int.natCast_dvd_natCast.2 hps_q).trans (htarget_step b)

end NonBlockingStrategy


end Papers.arxiv_2407_17947
