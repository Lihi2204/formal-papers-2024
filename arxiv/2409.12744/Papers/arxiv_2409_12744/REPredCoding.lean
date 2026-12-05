module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, Zhenjian Lu, Mikito
   Nanashima, "Optimal Coding for Randomized Kolmogorov Complexity and Its Applications",
   arXiv:2409.12744, https://arxiv.org/abs/2409.12744. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_12744.UniversalPKDist
import CslibFrontier.Computability.Kolmogorov.LevinCoding
import CslibFrontier.Computability.Kolmogorov.MartinLof
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections

/-!
# Section 4.3 (Part 4): `REPred` Levin Coding over `pkDistQ`

Provides `exists_kPlain_le_neg_logb_pkDistQ_of_checkBad`, the shared lower-semicomputable Levin
coding lemma for monotone computable `REPred` error families weighted over the universal
`pK^t`-sampling distribution `pkDistQ`.
-/

public section

namespace Papers.arxiv_2409_12744

open Cslib Cslib.Kolmogorov Cslib.Kolmogorov.DescriptionMethod Cslib.BitString Filter
  Turing.MultiTapeTM
open scoped BigOperators Topology

private theorem exists_kPlain_le_universalPrefixBits_add_q :
    ∃ c : ℕ, ∀ x : List Bool, kPlain x ≤ universalPrefixBits.complexity x + c := by
  obtain ⟨eval, heval, hprod⟩ := DescriptionMethod.isPartrec_universalPrefixBits
  have hpart : Partrec (fun p : List Bool => (eval p).map Encodable.encode) :=
    heval.map (Computable.encode.comp Computable.snd)
  obtain ⟨c, hc⟩ := DescriptionMethod.exists_ecomplexity_universal_le_of_partrec hpart
  refine ⟨c, fun x => ?_⟩
  have hne : universalPrefixBits.ecomplexity x ≠ ⊤ :=
    DescriptionMethod.ecomplexity_universalPrefixBits_ne_top x
  obtain ⟨p, hp_prod, hp_len⟩ :=
    DescriptionMethod.exists_length_eq_ecomplexity (M := universalPrefixBits) (x := x) hne
  have hmem : Encodable.encode x ∈ (eval p).map Encodable.encode :=
    Part.mem_map Encodable.encode ((hprod p x).mp hp_prod)
  have hle := hc p (Encodable.encode x) hmem
  simpa [kPlain_eq, hp_len] using hle

private theorem hasSum_tsum_inv_prod_add_one :
    HasSum (fun t : ℕ => (1 : ℝ) / (((t + 1) * (t + 2) : ℕ) : ℝ)) 1 := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity)]
  have h_eq : (fun N : ℕ => ∑ t ∈ Finset.range N, (1 : ℝ) / (((t + 1) * (t + 2) : ℕ) : ℝ)) =
      fun N : ℕ => 1 - 1 / ((N + 1 : ℕ) : ℝ) := funext telescoping_inv_prod_q
  rw [h_eq]
  simpa using tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private lemma list_map_range_sum (n : ℕ) (f : ℕ → ℝ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      ih, Finset.sum_range_succ]

/-- Master `REPred` Levin coding lemma over `pkDistQ`:
given any computable `weight t n α > 0` and any monotone-in-`s` computable predicate
`checkBad t n α x y s` whose `(t, n, α)` weighted `pkDistQ` sum over `BitString n × BitString n` is
at most `1` for all `α < n ≤ t`, every `(t, n, α, x, y)` accepted at step `s` with positive
`pkDistQ` mass satisfies
`K(encPair(x, y)) ≤ -log₂ pkDistQ_{⟨n+1, t⟩}(padBits M x, padBits M y) - log₂(weight t n α) +
  6 * log₂(t + 2) + c`. -/
theorem exists_kPlain_le_neg_logb_pkDistQ_of_checkBad
    {weight : ℕ → ℕ → ℕ → ℕ}
    (hweight_comp : Computable (fun a : (ℕ × ℕ) × ℕ => weight a.1.1 a.1.2 a.2))
    (hweight_pos : ∀ t n α, 0 < weight t n α)
    {checkBad : ℕ → ℕ → ℕ → List Bool → List Bool → ℕ → Bool}
    (hcheck_comp : Computable (fun a : ((ℕ × ℕ) × ℕ) × ((List Bool × List Bool) × ℕ) =>
      checkBad a.1.1.1 a.1.1.2 a.1.2 a.2.1.1 a.2.1.2 a.2.2))
    (hcheck_mono : ∀ t n α x y s,
      checkBad t n α x y s = true → checkBad t n α x y (s + 1) = true)
    (hbound : ∀ t n α, α < n → n ≤ t →
      ∑ xy : BitString n × BitString n,
        (@ite ℝ (∃ s, checkBad t n α (List.ofFn xy.1) (List.ofFn xy.2) s = true)
          (Classical.propDecidable _)
          ((pkDistQ (Nat.pair (n + 1) t)
            (padBits (Nat.pair (n + 1) t) (List.ofFn xy.1),
             padBits (Nat.pair (n + 1) t) (List.ofFn xy.2))).toReal *
            (weight t n α : ℝ))
          0) ≤ 1) :
    ∃ c₁ : ℕ, ∀ t n α x y s, α < n → n ≤ t → x.length = n → y.length = n →
      checkBad t n α x y s = true →
      0 < (pkDistQ (Nat.pair (n + 1) t)
        (padBits (Nat.pair (n + 1) t) x, padBits (Nat.pair (n + 1) t) y)).toReal →
      ((kPlain (encPair encBits encBits (x, y))).toNat : ℝ) ≤
        -Real.logb 2 ((pkDistQ (Nat.pair (n + 1) t)
          (padBits (Nat.pair (n + 1) t) x, padBits (Nat.pair (n + 1) t) y)).toReal) -
          Real.logb 2 (weight t n α : ℝ) + 6 * Real.logb 2 ((t + 2 : ℕ) : ℝ) + c₁ := by
  classical
  let termAtStep : ℕ → ℕ → List Bool → List Bool → ℕ → ℝ := fun t α x y S =>
    if α < x.length ∧ x.length ≤ t ∧ x.length = y.length ∧
        checkBad t x.length α x y S = true then
      let n := x.length
      let M := Nat.pair (n + 1) t
      (pkDistQ M (padBits M x, padBits M y)).toReal * (weight t n α : ℝ) /
        (((t + 1) * (t + 2) * (n + 1) * (n + 2) * (α + 1) * (α + 2) : ℕ) : ℝ)
    else 0
  let termVal : ℕ → ℕ → List Bool → List Bool → ℝ := fun t α x y =>
    if α < x.length ∧ x.length ≤ t ∧ x.length = y.length ∧
        ∃ s, checkBad t x.length α x y s = true then
      let n := x.length
      let M := Nat.pair (n + 1) t
      (pkDistQ M (padBits M x, padBits M y)).toReal * (weight t n α : ℝ) /
        (((t + 1) * (t + 2) * (n + 1) * (n + 2) * (α + 1) * (α + 2) : ℕ) : ℝ)
    else 0
  let innerSum : ℕ → List Bool → List Bool → ℝ := fun t x y =>
    ∑ α ∈ Finset.range x.length, termVal t α x y
  let μ : List Bool → ℝ := fun z =>
    let x := unframe z
    let y := dropFrame z
    if z = encPair encBits encBits (x, y) ∧ x.length = y.length then
      ∑' t : ℕ, innerSum t x y
    else 0
  have hcheck_mono_le : ∀ t n α x y {s₁ s₂ : ℕ}, s₁ ≤ s₂ →
      checkBad t n α x y s₁ = true → checkBad t n α x y s₂ = true := by
    intro t n α x y s₁ s₂ hle hs₁
    induction hle with
    | refl => exact hs₁
    | step _ ih => exact hcheck_mono t n α x y _ ih
  have htermAt_nonneg : ∀ t α x y S, 0 ≤ termAtStep t α x y S := fun t α x y S => by
    dsimp only [termAtStep]; split_ifs <;> positivity
  have hterm_nonneg : ∀ t α x y, 0 ≤ termVal t α x y := fun t α x y => by
    dsimp only [termVal]; split_ifs <;> positivity
  have hinner_nonneg : ∀ t x y, 0 ≤ innerSum t x y := fun t x y =>
    Finset.sum_nonneg fun α _ => hterm_nonneg t α x y
  have htermAt_mono : ∀ t α x y {S₁ S₂ : ℕ}, S₁ ≤ S₂ →
      termAtStep t α x y S₁ ≤ termAtStep t α x y S₂ := by
    intro t α x y S₁ S₂ hS
    dsimp only [termAtStep]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 ⟨h1.1, h1.2.1, h1.2.2.1, hcheck_mono_le t x.length α x y hS h1.2.2.2⟩
    · positivity
    · exact le_rfl
  have htermAt_le_val : ∀ t α x y S, termAtStep t α x y S ≤ termVal t α x y := by
    intro t α x y S
    dsimp only [termAtStep, termVal]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; exact h2 ⟨h1.1, h1.2.1, h1.2.2.1, ⟨S, h1.2.2.2⟩⟩
    · positivity
    · exact le_rfl
  have hq_le_one : ∀ t n α (x y : List Bool), α < n → n ≤ t → x.length = n → y.length = n →
      (∃ s, checkBad t n α x y s = true) →
      (pkDistQ (Nat.pair (n + 1) t)
        (padBits (Nat.pair (n + 1) t) x, padBits (Nat.pair (n + 1) t) y)).toReal *
        (weight t n α : ℝ) ≤ 1 := by
    intro t n α x y hα hnt hx hy hex
    let ux : BitString n := BitString.ofList n x
    let uy : BitString n := BitString.ofList n y
    have hux : List.ofFn ux = x := BitString.ofFn_ofList hx
    have huy : List.ofFn uy = y := BitString.ofFn_ofList hy
    have hpt := Finset.single_le_sum (f := fun xy : BitString n × BitString n =>
      if ∃ s, checkBad t n α (List.ofFn xy.1) (List.ofFn xy.2) s = true then
        (pkDistQ (Nat.pair (n + 1) t)
          (padBits (Nat.pair (n + 1) t) (List.ofFn xy.1),
           padBits (Nat.pair (n + 1) t) (List.ofFn xy.2))).toReal * (weight t n α : ℝ)
      else 0) (fun _ _ => by split_ifs <;> positivity) (Finset.mem_univ (ux, uy))
    simp only [hux, huy, hex, ↓reduceIte] at hpt
    exact hpt.trans (hbound t n α hα hnt)
  have hinner_le : ∀ t x y,
      innerSum t x y ≤ 1 / (((t + 1) * (t + 2) : ℕ) : ℝ) := by
    intro t x y
    let n := x.length
    have hsum1 : innerSum t x y ≤
        ∑ α ∈ Finset.range n, (1 : ℝ) / (((t + 1) * (t + 2) * (α + 1) * (α + 2) : ℕ) : ℝ) := by
      refine Finset.sum_le_sum fun α hα => ?_
      dsimp only [termVal]
      split_ifs with hcond
      · have hq := hq_le_one t n α x y (Finset.mem_range.mp hα) hcond.2.1 rfl hcond.2.2.1.symm
          hcond.2.2.2
        have hden : (((t + 1) * (t + 2) * (α + 1) * (α + 2) : ℕ) : ℝ) ≤
            (((t + 1) * (t + 2) * (n + 1) * (n + 2) * (α + 1) * (α + 2) : ℕ) : ℝ) := by
          have h1 : (t + 1) * (t + 2) * (α + 1) * (α + 2) ≤
              (t + 1) * (t + 2) * (n + 1) * (n + 2) * (α + 1) * (α + 2) := by
            have heq : (t + 1) * (t + 2) * (n + 1) * (n + 2) * (α + 1) * (α + 2) =
                ((t + 1) * (t + 2) * (α + 1) * (α + 2)) * ((n + 1) * (n + 2)) := by ring
            rw [heq]
            exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
          exact_mod_cast h1
        calc _ ≤ 1 / (((t + 1) * (t + 2) * (n + 1) * (n + 2) * (α + 1) * (α + 2) : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right hq (by positivity)
          _ ≤ _ := one_div_le_one_div_of_le (by positivity) hden
      · positivity
    refine hsum1.trans ?_
    have hfac : ∀ α : ℕ, (1 : ℝ) / (((t + 1) * (t + 2) * (α + 1) * (α + 2) : ℕ) : ℝ) =
        (1 / (((t + 1) * (t + 2) : ℕ) : ℝ)) * (1 / (((α + 1) * (α + 2) : ℕ) : ℝ)) := fun α => by
      rw [one_div_mul_one_div]; congr 1; push_cast; ring
    simp_rw [hfac, ← Finset.mul_sum, telescoping_inv_prod_q]
    refine mul_le_of_le_one_right (by positivity) ?_
    have : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hsumm_inner : ∀ x y, Summable fun t => innerSum t x y := fun x y =>
    Summable.of_nonneg_of_le (fun t => hinner_nonneg t x y) (fun t => hinner_le t x y)
      hasSum_tsum_inv_prod_add_one.summable
  have hnonneg_μ : ∀ z, 0 ≤ μ z := fun z => by
    dsimp only [μ]; split_ifs
    · exact tsum_nonneg fun t => hinner_nonneg t _ _
    · exact le_rfl
  have hfin_le : ∀ F : Finset (List Bool), ∑ z ∈ F, μ z ≤ 1 := by
    intro F
    have htrunc : ∀ T : ℕ,
        ∑ z ∈ F, (if z = encPair encBits encBits (unframe z, dropFrame z) ∧
            (unframe z).length = (dropFrame z).length then
          ∑ t ∈ Finset.range T, innerSum t (unframe z) (dropFrame z) else 0) ≤ 1 := by
      intro T
      let G := F.filter fun z =>
        z = encPair encBits encBits (unframe z, dropFrame z) ∧
        (unframe z).length = (dropFrame z).length
      have hG : ∑ z ∈ F, (if z = encPair encBits encBits (unframe z, dropFrame z) ∧
            (unframe z).length = (dropFrame z).length then
          ∑ t ∈ Finset.range T, innerSum t (unframe z) (dropFrame z) else 0) =
          ∑ t ∈ Finset.range T, ∑ z ∈ G, innerSum t (unframe z) (dropFrame z) := by
        have hGF : ∑ z ∈ G, ∑ t ∈ Finset.range T, innerSum t (unframe z) (dropFrame z) =
            ∑ z ∈ F, (if z = encPair encBits encBits (unframe z, dropFrame z) ∧
              (unframe z).length = (dropFrame z).length then
            ∑ t ∈ Finset.range T, innerSum t (unframe z) (dropFrame z) else 0) := by
          dsimp only [G]
          rw [Finset.sum_filter]
        rw [← hGF]
        exact Finset.sum_comm
      rw [hG]
      have hper_t : ∀ t ∈ Finset.range T,
          ∑ z ∈ G, innerSum t (unframe z) (dropFrame z) ≤
            1 / (((t + 1) * (t + 2) : ℕ) : ℝ) := by
        intro t _
        let H := G.filter fun z => (unframe z).length ≤ t
        have hzero_out : ∀ z ∈ G, z ∉ H → innerSum t (unframe z) (dropFrame z) = 0 := by
          intro z hz hnot
          have hgt : ¬ (unframe z).length ≤ t := fun h => hnot (Finset.mem_filter.mpr ⟨hz, h⟩)
          refine Finset.sum_eq_zero fun α _ => ?_
          dsimp only [termVal]
          exact ite_eq_right_iff.mpr fun hc => False.elim (hgt hc.2.1)
        have hG_H : ∑ z ∈ G, innerSum t (unframe z) (dropFrame z) =
            ∑ z ∈ H, innerSum t (unframe z) (dropFrame z) := by
          rw [← Finset.sum_subset (Finset.filter_subset _ _) hzero_out]
        rw [hG_H, ← Finset.sum_fiberwise_of_maps_to (g := fun z => (unframe z).length)
          (t := Finset.range (t + 1)) (fun z hz =>
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hz).2))]
        have hper_n : ∀ n ∈ Finset.range (t + 1),
            ∑ z ∈ H.filter (fun z => (unframe z).length = n),
              innerSum t (unframe z) (dropFrame z) ≤
              1 / (((t + 1) * (t + 2) * (n + 1) * (n + 2) : ℕ) : ℝ) := by
          intro n hn_mem
          have hnt : n ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn_mem)
          let Hn := H.filter fun z => (unframe z).length = n
          have hswap : ∑ z ∈ Hn, innerSum t (unframe z) (dropFrame z) =
              ∑ α ∈ Finset.range n, ∑ z ∈ Hn, termVal t α (unframe z) (dropFrame z) := by
            have hcon : ∑ z ∈ Hn, innerSum t (unframe z) (dropFrame z) =
                ∑ z ∈ Hn, ∑ α ∈ Finset.range n, termVal t α (unframe z) (dropFrame z) :=
              Finset.sum_congr rfl fun z hz => by
                dsimp only [innerSum]
                rw [(Finset.mem_filter.mp hz).2]
            rw [hcon]; exact Finset.sum_comm
          rw [hswap]
          have hper_α : ∀ α ∈ Finset.range n,
              ∑ z ∈ Hn, termVal t α (unframe z) (dropFrame z) ≤
                1 / (((t + 1) * (t + 2) * (n + 1) * (n + 2) * (α + 1) * (α + 2) : ℕ) : ℝ) := by
            intro α hα
            have hα_lt : α < n := Finset.mem_range.mp hα
            let badFun : BitString n × BitString n → ℝ := fun xy =>
              if ∃ s, checkBad t n α (List.ofFn xy.1) (List.ofFn xy.2) s = true then
                (pkDistQ (Nat.pair (n + 1) t)
                  (padBits (Nat.pair (n + 1) t) (List.ofFn xy.1),
                   padBits (Nat.pair (n + 1) t) (List.ofFn xy.2))).toReal * (weight t n α : ℝ)
              else 0
            let toBS : List Bool → BitString n × BitString n := fun z =>
              (BitString.ofList n (unframe z), BitString.ofList n (dropFrame z))
            have hinj : Set.InjOn toBS (Hn : Set (List Bool)) := by
              intro z₁ hz₁ z₂ hz₂ heq
              have h1 := Finset.mem_filter.mp hz₁
              have h1G := Finset.mem_filter.mp (Finset.mem_filter.mp h1.1).1
              have h2 := Finset.mem_filter.mp hz₂
              have h2G := Finset.mem_filter.mp (Finset.mem_filter.mp h2.1).1
              have hx1 : (unframe z₁).length = n := h1.2
              have hy1 : (dropFrame z₁).length = n := h1G.2.2.symm.trans hx1
              have hx2 : (unframe z₂).length = n := h2.2
              have hy2 : (dropFrame z₂).length = n := h2G.2.2.symm.trans hx2
              have he1 := congrArg Prod.fst heq
              have he2 := congrArg Prod.snd heq
              have hu : unframe z₁ = unframe z₂ := by
                have := congrArg (List.ofFn (α := Bool)) he1
                rwa [BitString.ofFn_ofList hx1, BitString.ofFn_ofList hx2] at this
              have hv : dropFrame z₁ = dropFrame z₂ := by
                have := congrArg (List.ofFn (α := Bool)) he2
                rwa [BitString.ofFn_ofList hy1, BitString.ofFn_ofList hy2] at this
              calc z₁ = encPair encBits encBits (unframe z₁, dropFrame z₁) := h1G.2.1
                _ = encPair encBits encBits (unframe z₂, dropFrame z₂) := by rw [hu, hv]
                _ = z₂ := h2G.2.1.symm
            have hle_sum : ∑ z ∈ Hn, termVal t α (unframe z) (dropFrame z) =
                (∑ z ∈ Hn, (if ∃ s, checkBad t n α (unframe z) (dropFrame z) s = true then
                  (pkDistQ (Nat.pair (n + 1) t)
                    (padBits (Nat.pair (n + 1) t) (unframe z),
                     padBits (Nat.pair (n + 1) t) (dropFrame z))).toReal * (weight t n α : ℝ)
                else 0)) /
                  (((t + 1) * (t + 2) * (n + 1) * (n + 2) * (α + 1) * (α + 2) : ℕ) : ℝ) := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun z hz => ?_
              have hzn : (unframe z).length = n := (Finset.mem_filter.mp hz).2
              have hzG := Finset.mem_filter.mp (Finset.mem_filter.mp
                (Finset.mem_filter.mp hz).1).1
              have hyn : n = (dropFrame z).length := hzn ▸ hzG.2.2
              dsimp only [termVal]
              simp only [hzn]
              by_cases hex : ∃ s, checkBad t n α (unframe z) (dropFrame z) s = true
              · have hcond : α < n ∧ n ≤ t ∧ n = (dropFrame z).length ∧
                    ∃ s, checkBad t n α (unframe z) (dropFrame z) s = true :=
                  ⟨hα_lt, hnt, hyn, hex⟩
                rw [ite_eq_left_iff.mpr fun h => False.elim (h hcond),
                  ite_eq_left_iff.mpr fun h => False.elim (h hex)]
              · rw [ite_eq_right_iff.mpr fun h => False.elim (hex h.2.2.2),
                  ite_eq_right_iff.mpr fun h => False.elim (hex h), zero_div]
            rw [hle_sum]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            have hcon_bs : (∑ z ∈ Hn, (if ∃ s, checkBad t n α (unframe z) (dropFrame z) s = true
                then (pkDistQ (Nat.pair (n + 1) t)
                  (padBits (Nat.pair (n + 1) t) (unframe z),
                   padBits (Nat.pair (n + 1) t) (dropFrame z))).toReal * (weight t n α : ℝ)
                else 0)) = ∑ xy ∈ Hn.image toBS, badFun xy := by
              rw [Finset.sum_image (fun a ha b hb heq => hinj ha hb heq)]
              refine Finset.sum_congr rfl fun z hz => ?_
              have hzn : (unframe z).length = n := (Finset.mem_filter.mp hz).2
              have hzG := Finset.mem_filter.mp (Finset.mem_filter.mp
                (Finset.mem_filter.mp hz).1).1
              have hyn : (dropFrame z).length = n := hzG.2.2.symm.trans hzn
              simp [badFun, toBS, BitString.ofFn_ofList hzn, BitString.ofFn_ofList hyn]
            rw [hcon_bs]
            refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun _ _ _ => by dsimp only [badFun]; split_ifs <;> positivity)
                (hbound t n α hα_lt hnt)
          refine (Finset.sum_le_sum hper_α).trans ?_
          have hfac : ∀ α : ℕ,
              (1 : ℝ) / (((t + 1) * (t + 2) * (n + 1) * (n + 2) * (α + 1) * (α + 2) : ℕ) : ℝ) =
              (1 / (((t + 1) * (t + 2) * (n + 1) * (n + 2) : ℕ) : ℝ)) *
                (1 / (((α + 1) * (α + 2) : ℕ) : ℝ)) := fun α => by
            rw [one_div_mul_one_div]; congr 1; push_cast; ring
          simp_rw [hfac, ← Finset.mul_sum, telescoping_inv_prod_q]
          refine mul_le_of_le_one_right (by positivity) ?_
          have : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
          linarith
        refine (Finset.sum_le_sum hper_n).trans ?_
        have hfac : ∀ n : ℕ,
            (1 : ℝ) / (((t + 1) * (t + 2) * (n + 1) * (n + 2) : ℕ) : ℝ) =
            (1 / (((t + 1) * (t + 2) : ℕ) : ℝ)) *
              (1 / (((n + 1) * (n + 2) : ℕ) : ℝ)) := fun n => by
          rw [one_div_mul_one_div]; congr 1; push_cast; ring
        simp_rw [hfac, ← Finset.mul_sum, telescoping_inv_prod_q]
        refine mul_le_of_le_one_right (by positivity) ?_
        have : (0 : ℝ) ≤ 1 / ((t + 1 + 1 : ℕ) : ℝ) := by positivity
        linarith
      refine (Finset.sum_le_sum hper_t).trans ?_
      rw [telescoping_inv_prod_q]
      have : (0 : ℝ) ≤ 1 / ((T + 1 : ℕ) : ℝ) := by positivity
      linarith
    have htend_F : Tendsto (fun T : ℕ => ∑ z ∈ F,
        (if z = encPair encBits encBits (unframe z, dropFrame z) ∧
            (unframe z).length = (dropFrame z).length then
          ∑ t ∈ Finset.range T, innerSum t (unframe z) (dropFrame z) else 0)) atTop
        (𝓝 (∑ z ∈ F, μ z)) := by
      have hterm : ∀ z : List Bool, Tendsto (fun T : ℕ =>
          if z = encPair encBits encBits (unframe z, dropFrame z) ∧
              (unframe z).length = (dropFrame z).length then
            ∑ t ∈ Finset.range T, innerSum t (unframe z) (dropFrame z) else 0)
          atTop (𝓝 (μ z)) := fun z => by
        dsimp only [μ]
        split_ifs
        · exact (hsumm_inner _ _).hasSum.tendsto_sum_nat
        · exact tendsto_const_nhds
      clear htrunc
      induction F using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hterm a).add ih
    exact le_of_tendsto htend_F (Eventually.of_forall htrunc)
  have hsumm_μ : Summable μ := summable_of_sum_le hnonneg_μ hfin_le
  have htsum_le1 : ∑' z, μ z ≤ 1 := hsumm_μ.tsum_le_of_sum_le hfin_le
  let pairStep : List Bool → ℕ → ℕ → ℕ → ℕ × ℕ := fun z S t α =>
    let n := (unframe z).length
    let M := Nat.pair (n + 1) t
    if n ≤ t ∧ checkBad t n α (unframe z) (dropFrame z) S = true then
      (pkExactNum n t (padBits M (unframe z)) (padBits M (dropFrame z)) * weight t n α,
       pkExactDen n t * ((t + 1) * (t + 2) * (n + 1) * (n + 2) * (α + 1) * (α + 2)))
    else (0, 1)
  let approxPair : List Bool → ℕ → ℕ × ℕ := fun z S =>
    let x := unframe z
    let y := dropFrame z
    if z = encPair encBits encBits (x, y) ∧ x.length = y.length then
      (List.range (S + 1)).foldl (fun acc t =>
        (List.range x.length).foldl (fun acc2 α => ratAdd acc2 (pairStep z S t α)) acc) (0, 1)
    else (0, 1)
  have hpairStep_pos : ∀ z S t α, 0 < (pairStep z S t α).2 := fun z S t α => by
    dsimp only [pairStep]
    split_ifs
    · exact Nat.mul_pos (pkExactDen_pos _ _) (by positivity)
    · exact Nat.one_pos
  have hpairStep_val : ∀ z S t α, α < (unframe z).length →
      (unframe z).length = (dropFrame z).length →
      ((pairStep z S t α).1 : ℝ) / ((pairStep z S t α).2 : ℝ) =
        termAtStep t α (unframe z) (dropFrame z) S := by
    intro z S t α hα hlen
    dsimp only [pairStep, termAtStep]
    split_ifs with h1 h2 h2
    · set n := (unframe z).length
      set M := Nat.pair (n + 1) t
      rw [pkDistQ_toReal_eq]
      have hden0 : (pkExactDen n t : ℝ) ≠ 0 := by exact_mod_cast (pkExactDen_pos n t).ne'
      have hden6 : (((t + 1) * (t + 2) * (n + 1) * (n + 2) * (α + 1) * (α + 2) : ℕ) : ℝ) ≠ 0 := by
        positivity
      push_cast
      field_simp [hden0, hden6]
    · exfalso; exact h2 ⟨hα, h1.1, hlen, h1.2⟩
    · exfalso; exact h1 ⟨h2.2.1, h2.2.2.2⟩
    · simp
  have hfold_alpha : ∀ z S t (l : List ℕ) (acc : ℕ × ℕ), 0 < acc.2 →
      0 < (l.foldl (fun acc2 α => ratAdd acc2 (pairStep z S t α)) acc).2 ∧
      (((l.foldl (fun acc2 α => ratAdd acc2 (pairStep z S t α)) acc).1 : ℝ) /
       ((l.foldl (fun acc2 α => ratAdd acc2 (pairStep z S t α)) acc).2 : ℝ)) =
      (acc.1 : ℝ) / (acc.2 : ℝ) +
        (l.map fun α => ((pairStep z S t α).1 : ℝ) / ((pairStep z S t α).2 : ℝ)).sum := by
    intro z S t l
    induction l with
    | nil => intro acc hacc; simp [hacc]
    | cons α tl ih =>
      intro acc hacc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      have h1 := ratAdd_pos hacc (hpairStep_pos z S t α)
      obtain ⟨hp, hv⟩ := ih _ h1
      refine ⟨hp, ?_⟩
      rw [hv, ratAdd_val hacc (hpairStep_pos z S t α)]
      ring
  have hfold_t : ∀ z S (lt : List ℕ) (acc : ℕ × ℕ), 0 < acc.2 →
      0 < (lt.foldl (fun acc t =>
        (List.range (unframe z).length).foldl (fun acc2 α => ratAdd acc2 (pairStep z S t α)) acc)
        acc).2 ∧
      (((lt.foldl (fun acc t =>
        (List.range (unframe z).length).foldl (fun acc2 α => ratAdd acc2 (pairStep z S t α)) acc)
        acc).1 : ℝ) /
       ((lt.foldl (fun acc t =>
        (List.range (unframe z).length).foldl (fun acc2 α => ratAdd acc2 (pairStep z S t α)) acc)
        acc).2 : ℝ)) =
      (acc.1 : ℝ) / (acc.2 : ℝ) +
        (lt.map fun t => ((List.range (unframe z).length).map fun α =>
          ((pairStep z S t α).1 : ℝ) / ((pairStep z S t α).2 : ℝ)).sum).sum := by
    intro z S lt
    induction lt with
    | nil => intro acc hacc; simp [hacc]
    | cons t tl ih =>
      intro acc hacc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      obtain ⟨h1pos, h1val⟩ := hfold_alpha z S t (List.range (unframe z).length) acc hacc
      obtain ⟨hp, hv⟩ := ih _ h1pos
      refine ⟨hp, ?_⟩
      rw [hv, h1val]
      ring
  have happrox_pos : ∀ z S, 0 < (approxPair z S).2 := fun z S => by
    dsimp only [approxPair]
    split_ifs
    · exact (hfold_t z S (List.range (S + 1)) (0, 1) Nat.one_pos).1
    · exact Nat.one_pos
  have happrox_val : ∀ z S,
      ((approxPair z S).1 : ℝ) / ((approxPair z S).2 : ℝ) =
      if z = encPair encBits encBits (unframe z, dropFrame z) ∧
          (unframe z).length = (dropFrame z).length then
        ∑ t ∈ Finset.range (S + 1),
          ∑ α ∈ Finset.range (unframe z).length, termAtStep t α (unframe z) (dropFrame z) S
      else 0 := by
    intro z S
    dsimp only [approxPair]
    split_ifs with hz
    · have hval := (hfold_t z S (List.range (S + 1)) (0, 1) Nat.one_pos).2
      rw [hval]
      simp only [Nat.cast_zero, Nat.cast_one, zero_div, zero_add]
      rw [list_map_range_sum]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [list_map_range_sum]
      refine Finset.sum_congr rfl fun α hα => ?_
      exact hpairStep_val z S t α (Finset.mem_range.mp hα) hz.2
    · simp
  have happrox_mono : ∀ z,
    Monotone fun S => ((approxPair z S).1 : ℝ) / ((approxPair z S).2 : ℝ) := by
    intro z S₁ S₂ hS
    dsimp only
    rw [happrox_val, happrox_val]
    split_ifs with hz
    · calc ∑ t ∈ Finset.range (S₁ + 1),
            ∑ α ∈ Finset.range (unframe z).length, termAtStep t α (unframe z) (dropFrame z) S₁
          ≤ ∑ t ∈ Finset.range (S₁ + 1),
            ∑ α ∈ Finset.range (unframe z).length, termAtStep t α (unframe z) (dropFrame z) S₂ :=
              Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun α _ =>
                htermAt_mono t α _ _ hS
        _ ≤ ∑ t ∈ Finset.range (S₂ + 1),
            ∑ α ∈ Finset.range (unframe z).length, termAtStep t α (unframe z) (dropFrame z) S₂ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hS))
                fun _ _ _ => Finset.sum_nonneg fun _ _ => htermAt_nonneg _ _ _ _ _
    · exact le_rfl
  have happrox_tend : ∀ z,
      Tendsto (fun S => ((approxPair z S).1 : ℝ) / ((approxPair z S).2 : ℝ)) atTop (𝓝 (μ z)) := by
    intro z
    by_cases hz : z = encPair encBits encBits (unframe z, dropFrame z) ∧
        (unframe z).length = (dropFrame z).length
    · rw [Metric.tendsto_atTop]
      intro ε hε
      have hμz : μ z = ∑' t : ℕ, innerSum t (unframe z) (dropFrame z) := by
        dsimp only [μ]
        exact ite_eq_left_iff.mpr fun h => False.elim (h hz)
      have htend_part := (hsumm_inner (unframe z) (dropFrame z)).hasSum.tendsto_sum_nat
      obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp htend_part ε hε
      have hT₀_le := hT₀ T₀ le_rfl
      rw [Real.dist_eq, abs_lt] at hT₀_le
      let x := unframe z
      let y := dropFrame z
      let wit : ℕ × ℕ → ℕ := fun p =>
        if h : ∃ s, checkBad p.1 x.length p.2 x y s = true then Classical.choose h else 0
      let S₀ := max T₀ ((Finset.range T₀ ×ˢ Finset.range x.length).sup wit)
      refine ⟨S₀, fun S hS => ?_⟩
      have hST₀ : T₀ ≤ S := le_trans (le_max_left _ _) hS
      have hval_S : ((approxPair z S).1 : ℝ) / ((approxPair z S).2 : ℝ) =
          ∑ t ∈ Finset.range (S + 1),
            ∑ α ∈ Finset.range x.length, termAtStep t α x y S := by
        rw [happrox_val]
        exact ite_eq_left_iff.mpr fun h => False.elim (h hz)
      have hlow : ∑ t ∈ Finset.range T₀, innerSum t x y ≤
          ((approxPair z S).1 : ℝ) / ((approxPair z S).2 : ℝ) := by
        rw [hval_S]
        have hpart1 : ∑ t ∈ Finset.range T₀, innerSum t x y =
            ∑ t ∈ Finset.range T₀, ∑ α ∈ Finset.range x.length, termAtStep t α x y S := by
          refine Finset.sum_congr rfl fun t ht => Finset.sum_congr rfl fun α hα => ?_
          dsimp only [termVal, termAtStep]
          by_cases hcond : α < x.length ∧ x.length ≤ t ∧ x.length = y.length
          · by_cases hex : ∃ s, checkBad t x.length α x y s = true
            · have hs_le : wit (t, α) ≤ S := by
                have hmem : (t, α) ∈ Finset.range T₀ ×ˢ Finset.range x.length :=
                  Finset.mem_product.mpr ⟨ht, hα⟩
                exact le_trans (Finset.le_sup hmem) (le_trans (le_max_right _ _) hS)
              have hch : checkBad t x.length α x y (wit (t, α)) = true := by
                have hwit : wit (t, α) = Classical.choose hex := by
                  dsimp only [wit]; split_ifs; rfl
                rw [hwit]
                exact Classical.choose_spec hex
              have hS_true : checkBad t x.length α x y S = true :=
                hcheck_mono_le t x.length α x y hs_le hch
              rw [ite_eq_left_iff.mpr (fun h => False.elim (h ⟨hcond.1, hcond.2.1, hcond.2.2,
                hex⟩)),
                ite_eq_left_iff.mpr (fun h => False.elim (h ⟨hcond.1, hcond.2.1, hcond.2.2,
                  hS_true⟩))]
            · have hS_false : ¬ checkBad t x.length α x y S = true := fun h => hex ⟨S, h⟩
              rw [ite_eq_right_iff.mpr (fun h => False.elim (hex h.2.2.2)),
                ite_eq_right_iff.mpr (fun h => False.elim (hS_false h.2.2.2))]
          · have h1 : ¬ (α < x.length ∧ x.length ≤ t ∧ x.length = y.length ∧
                ∃ s, checkBad t x.length α x y s = true) := fun hc =>
              hcond ⟨hc.1, hc.2.1, hc.2.2.1⟩
            have h2 : ¬ (α < x.length ∧ x.length ≤ t ∧ x.length = y.length ∧
                checkBad t x.length α x y S = true) := fun hc =>
              hcond ⟨hc.1, hc.2.1, hc.2.2.1⟩
            rw [ite_eq_right_iff.mpr (fun hc => False.elim (h1 hc)),
              ite_eq_right_iff.mpr (fun hc => False.elim (h2 hc))]
        rw [hpart1]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_succ_of_le hST₀))
          fun _ _ _ => Finset.sum_nonneg fun _ _ => htermAt_nonneg _ _ _ _ _
      have hhigh : ((approxPair z S).1 : ℝ) / ((approxPair z S).2 : ℝ) ≤ μ z := by
        rw [hval_S, hμz]
        calc ∑ t ∈ Finset.range (S + 1), ∑ α ∈ Finset.range x.length, termAtStep t α x y S
            ≤ ∑ t ∈ Finset.range (S + 1), innerSum t x y :=
              Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun α _ => htermAt_le_val t α x y S
          _ ≤ ∑' t : ℕ, innerSum t x y :=
              (hsumm_inner x y).sum_le_tsum _ fun _ _ => hinner_nonneg _ _ _
      rw [Real.dist_eq, abs_lt]
      rw [← hμz] at hT₀_le
      constructor <;> linarith
    · have hconst : (fun S => ((approxPair z S).1 : ℝ) / ((approxPair z S).2 : ℝ)) =
      fun _ => 0 := by
        funext S
        rw [happrox_val]
        exact ite_eq_right_iff.mpr fun h => False.elim (hz h)
      have hμ0 : μ z = 0 := by
        dsimp only [μ]
        exact ite_eq_right_iff.mpr fun h => False.elim (hz h)
      rw [hconst, hμ0]
      exact tendsto_const_nhds
  have hrepFalse : Computable (fun n : ℕ => List.replicate n false) :=
    (ComputableInPolyTime.bitsReplicate false).isComputable.computable
      computable_encUnary Computable.id (fun _ => rfl)
  have hdecNat : Computable₂ (fun a b : ℕ => decide (a = b)) :=
    (PrimrecPred.decide Primrec.eq).to_comp
  have hdecBits : Computable₂ (fun a b : List Bool => decide (a = b)) :=
    (PrimrecPred.decide Primrec.eq).to_comp
  have hleNat : Computable₂ (fun a b : ℕ => decide (a ≤ b)) :=
    (PrimrecPred.decide Primrec.nat_le).to_comp
  have hand : Computable₂ and := Primrec.and.to_comp
  have hmul : Computable₂ (fun a b : ℕ => a * b) := Primrec.nat_mul.to_comp
  have hcomp_approx : Computable (fun a : List Bool × ℕ => approxPair a.1 a.2) := by
    have hunf : Computable unframe := ComputableInPolyTime.unframe.isComputable.computable_bits
    have hdrop : Computable dropFrame := ComputableInPolyTime.dropFrame.isComputable.computable_bits
    have hfr : Computable frame := ComputableInPolyTime.frame.isComputable.computable_bits
    have hencP : Computable (fun xy : List Bool × List Bool => encPair encBits encBits xy) :=
      (Primrec.list_append.to_comp.comp (hfr.comp Computable.fst) Computable.snd).of_eq
        fun xy => by simp [encPair_apply]
    have hpad : Computable (fun p : ℕ × List Bool => padBits p.1 p.2) :=
      (Primrec.list_append.to_comp.comp Computable.snd
        (hrepFalse.comp (Primrec.nat_sub.to_comp.comp Computable.fst
          (Primrec.list_length.to_comp.comp Computable.snd)))).of_eq fun _ => rfl
    have hpairStep_comp : Computable (fun q : (((List Bool × ℕ) × ℕ) × ℕ) =>
        pairStep q.1.1.1 q.1.1.2 q.1.2 q.2) := by
      have hz : Computable (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.1.1.1) :=
        Computable.fst.comp (Computable.fst.comp Computable.fst)
      have hS : Computable (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.1.1.2) :=
        Computable.snd.comp (Computable.fst.comp Computable.fst)
      have ht : Computable (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.1.2) :=
        Computable.snd.comp Computable.fst
      have hα : Computable (fun q : ((List Bool × ℕ) × ℕ) × ℕ => q.2) := Computable.snd
      have hx := hunf.comp hz
      have hy := hdrop.comp hz
      have hn := Primrec.list_length.to_comp.comp hx
      have hM := Primrec₂.natPair.to_comp.comp (Primrec.succ.to_comp.comp hn) ht
      have hle_nt := hleNat.comp hn ht
      have harg_chk := Computable.pair (Computable.pair (Computable.pair ht hn) hα)
        (Computable.pair (Computable.pair hx hy) hS)
      have hchk : Computable
          (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
            checkBad q.1.2 (unframe q.1.1.1).length q.2 (unframe q.1.1.1)
              (dropFrame q.1.1.1) q.1.1.2) :=
        (hcheck_comp.comp harg_chk).of_eq fun _ => rfl
      have hcond := hand.comp hle_nt hchk
      have hpx := hpad.comp (Computable.pair hM hx)
      have hpy := hpad.comp (Computable.pair hM hy)
      have harg_num := Computable.pair (Computable.pair hn ht) (Computable.pair hpx hpy)
      have hnum_q : Computable
          (fun q : ((List Bool × ℕ) × ℕ) × ℕ =>
            pkExactNum (unframe q.1.1.1).length q.1.2
              (padBits (Nat.pair ((unframe q.1.1.1).length + 1) q.1.2) (unframe q.1.1.1))
              (padBits (Nat.pair ((unframe q.1.1.1).length + 1) q.1.2) (dropFrame q.1.1.1))) :=
        (computable_pkExactNum.comp harg_num).of_eq fun _ => rfl
      have harg_w := Computable.pair (Computable.pair ht hn) hα
      have hw : Computable
          (fun q : ((List Bool × ℕ) × ℕ) × ℕ => weight q.1.2 (unframe q.1.1.1).length q.2) :=
        (hweight_comp.comp harg_w).of_eq fun _ => rfl
      have hnum := hmul.comp hnum_q hw
      have hden_q : Computable
          (fun q : ((List Bool × ℕ) × ℕ) × ℕ => pkExactDen (unframe q.1.1.1).length q.1.2) :=
        (computable_pkExactDen.comp (Computable.pair hn ht)).of_eq fun _ => rfl
      have hs1 : Computable (fun x : ℕ => x + 1) := Primrec.succ.to_comp
      have hs2 : Computable (fun x : ℕ => x + 2) := Primrec.succ.to_comp.comp Primrec.succ.to_comp
      have hm1 := hmul.comp (hs1.comp ht) (hs2.comp ht)
      have hm2 := hmul.comp (hs1.comp hn) (hs2.comp hn)
      have hm3 := hmul.comp (hs1.comp hα) (hs2.comp hα)
      have hden := hmul.comp hden_q (hmul.comp (hmul.comp hm1 hm2) hm3)
      have hthen : Computable (fun q : ((List Bool × ℕ) × ℕ) × ℕ => (
          pkExactNum (unframe q.1.1.1).length q.1.2
            (padBits (Nat.pair ((unframe q.1.1.1).length + 1) q.1.2) (unframe q.1.1.1))
            (padBits (Nat.pair ((unframe q.1.1.1).length + 1) q.1.2) (dropFrame q.1.1.1)) *
            weight q.1.2 (unframe q.1.1.1).length q.2,
          pkExactDen (unframe q.1.1.1).length q.1.2 *
            ((q.1.2 + 1) * (q.1.2 + 2) *
              ((unframe q.1.1.1).length + 1) * ((unframe q.1.1.1).length + 2) *
              (q.2 + 1) * (q.2 + 2)))) :=
        (Computable.pair hnum hden).of_eq fun q => by
          ext <;> simp [mul_assoc]
      exact (Computable.cond hcond hthen (Computable.const (0, 1))).of_eq fun q => by
        dsimp only [pairStep]
        split_ifs with h1 <;> simp_all
    have hfoldA_comp : Computable (fun p : (List Bool × ℕ) × ((ℕ × ℕ) × ℕ) =>
        (List.range (unframe p.1.1).length).foldl (fun acc2 α =>
          ratAdd acc2 (pairStep p.1.1 p.1.2 p.2.2 α)) p.2.1) := by
      have hp : Computable
          (Prod.fst : ((List Bool × ℕ) × ((ℕ × ℕ) × ℕ)) → List Bool × ℕ) := Computable.fst
      have hacc_t : Computable
          (Prod.snd : ((List Bool × ℕ) × ((ℕ × ℕ) × ℕ)) → (ℕ × ℕ) × ℕ) := Computable.snd
      have hlist := Primrec.list_range.to_comp.comp
        (Primrec.list_length.to_comp.comp (hunf.comp (Computable.fst.comp hp)))
      have hg := Computable.fst.comp hacc_t
      have hh : Computable₂
          (fun (p : (List Bool × ℕ) × ((ℕ × ℕ) × ℕ)) (aα : (ℕ × ℕ) × ℕ) =>
            ratAdd aα.1 (pairStep p.1.1 p.1.2 p.2.2 aα.2)) := by
        have hp2 : Computable
            (Prod.fst : ((List Bool × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) →
              (List Bool × ℕ) × ((ℕ × ℕ) × ℕ)) := Computable.fst
        have haα : Computable
            (Prod.snd : ((List Bool × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) →
              (ℕ × ℕ) × ℕ) := Computable.snd
        have harg := Computable.pair
          (Computable.pair (Computable.fst.comp hp2)
            (Computable.snd.comp (Computable.snd.comp hp2)))
          (Computable.snd.comp haα)
        have hstep_val : Computable
            (fun q : ((List Bool × ℕ) × ((ℕ × ℕ) × ℕ)) × ((ℕ × ℕ) × ℕ) =>
              pairStep q.1.1.1 q.1.1.2 q.1.2.2 q.2.2) :=
          (hpairStep_comp.comp harg).of_eq fun _ => rfl
        have hrat_in := Computable.pair (Computable.fst.comp haα) hstep_val
        exact (computable_ratAdd.comp hrat_in).of_eq fun _ => rfl
      exact (computable_list_foldl hlist hg hh).of_eq fun _ => rfl
    have hstepT : Computable₂ (fun (a : List Bool × ℕ) (acc_t : (ℕ × ℕ) × ℕ) =>
        (List.range (unframe a.1).length).foldl
          (fun acc2 α => ratAdd acc2 (pairStep a.1 a.2 acc_t.2 α)) acc_t.1) :=
      hfoldA_comp.of_eq fun _ => rfl
    have hfoldT_comp : Computable (fun a : List Bool × ℕ =>
        (List.range (a.2 + 1)).foldl (fun acc t =>
          (List.range (unframe a.1).length).foldl
            (fun acc2 α => ratAdd acc2 (pairStep a.1 a.2 t α)) acc) (0, 1)) :=
      (computable_list_foldl
        (Primrec.list_range.to_comp.comp (Primrec.succ.to_comp.comp Computable.snd))
        (Computable.const (0, 1)) hstepT).of_eq fun _ => rfl
    have ha : Computable (Prod.fst : List Bool × ℕ → List Bool) := Computable.fst
    have hx : Computable (fun a : List Bool × ℕ => unframe a.1) := hunf.comp ha
    have hy : Computable (fun a : List Bool × ℕ => dropFrame a.1) := hdrop.comp ha
    have hxy : Computable (fun a : List Bool × ℕ => (unframe a.1, dropFrame a.1)) :=
      Computable.pair hx hy
    have hcond1 : Computable (fun a : List Bool × ℕ =>
        decide (a.1 = encPair encBits encBits (unframe a.1, dropFrame a.1))) :=
      hdecBits.comp ha (hencP.comp hxy)
    have hcond2 : Computable (fun a : List Bool × ℕ =>
        decide ((unframe a.1).length = (dropFrame a.1).length)) :=
      hdecNat.comp (Primrec.list_length.to_comp.comp hx) (Primrec.list_length.to_comp.comp hy)
    have hcond : Computable (fun a : List Bool × ℕ =>
        decide (a.1 = encPair encBits encBits (unframe a.1, dropFrame a.1)) &&
          decide ((unframe a.1).length = (dropFrame a.1).length)) :=
      hand.comp hcond1 hcond2
    exact (Computable.cond hcond hfoldT_comp (Computable.const (0, 1))).of_eq fun a => by
      dsimp only [approxPair]
      by_cases h : a.1 = encPair encBits encBits (unframe a.1, dropFrame a.1) ∧
          (unframe a.1).length = (dropFrame a.1).length
      · have hb : (decide (a.1 = encPair encBits encBits (unframe a.1, dropFrame a.1)) &&
            decide ((unframe a.1).length = (dropFrame a.1).length)) = true := by
          rw [decide_eq_true h.1, decide_eq_true h.2, Bool.and_self]
        change cond _ _ _ = _
        rw [hb, ite_eq_left_iff.mpr fun hc => False.elim (hc h)]
        rfl
      · have hb : (decide (a.1 = encPair encBits encBits (unframe a.1, dropFrame a.1)) &&
            decide ((unframe a.1).length = (dropFrame a.1).length)) = false := by
          simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; tauto
        change cond _ _ _ = _
        rw [hb, ite_eq_right_iff.mpr fun hc => False.elim (h hc)]
        rfl
  have hnum_approx : Computable₂ (fun z S => (approxPair z S).1) :=
    (Computable.fst.comp hcomp_approx).of_eq fun _ => rfl
  have hden_approx : Computable₂ (fun z S => (approxPair z S).2) :=
    (Computable.snd.comp hcomp_approx).of_eq fun _ => rfl
  have hlsc : IsLowerSemicomputable μ :=
    isLowerSemicomputable_of_computable_monotone_tendsto
      hnum_approx hden_approx happrox_pos happrox_mono happrox_tend
  obtain ⟨cA, hcA⟩ := exists_complexity_universalPrefixBits_le_neg_logb_of_isLowerSemicomputable
    hnonneg_μ hsumm_μ htsum_le1 hlsc
  obtain ⟨cB, hcB⟩ := exists_kPlain_le_universalPrefixBits_add_q
  refine ⟨cA + cB, fun t n α x y s hα hnt hx hy hchk hqpos => ?_⟩
  set z := encPair encBits encBits (x, y)
  have hzu : unframe z = x := unframe_encPair encBits encBits x y
  have hzd : dropFrame z = y := dropFrame_encPair encBits encBits x y
  have hterm_pos : 0 < termVal t α x y := by
    dsimp only [termVal]
    have hex : ∃ s', checkBad t x.length α x y s' = true := ⟨s, hx ▸ hchk⟩
    have hcond : α < x.length ∧ x.length ≤ t ∧ x.length = y.length ∧
        ∃ s', checkBad t x.length α x y s' = true := ⟨hx ▸ hα, hx ▸ hnt, hx.trans hy.symm, hex⟩
    rw [ite_eq_left_iff.mpr fun h => False.elim (h hcond), hx]
    have hw : (0 : ℝ) < (weight t n α : ℝ) := by exact_mod_cast hweight_pos t n α
    positivity
  have hterm_le_inner : termVal t α x y ≤ innerSum t x y :=
    Finset.single_le_sum (fun α' _ => hterm_nonneg t α' x y) (Finset.mem_range.mpr (hx ▸ hα))
  have hinner_le_μ : innerSum t x y ≤ μ z := by
    dsimp only [μ]
    rw [hzu, hzd, ite_eq_left_iff.mpr fun h => False.elim (h ⟨rfl, hx.trans hy.symm⟩)]
    exact (hsumm_inner x y).le_tsum t fun _ _ => hinner_nonneg _ _ _
  have hterm_le_μ : termVal t α x y ≤ μ z := hterm_le_inner.trans hinner_le_μ
  have hμ_pos : 0 < μ z := lt_of_lt_of_le hterm_pos hterm_le_μ
  have hpref := hcA z hμ_pos
  have hk_le := hcB z
  have hne : kPlain z ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top _) hk_le
  have hnat : (kPlain z).toNat ≤ universalPrefixBits.complexity z + cB := by
    rw [← ENat.natCast_le_natCast, ENat.natCast_toNat hne]; exact hk_le
  have hreal : ((kPlain z).toNat : ℝ) ≤ (universalPrefixBits.complexity z : ℝ) + cB := by
    exact_mod_cast hnat
  have hterm_eq : termVal t α x y =
      (pkDistQ (Nat.pair (n + 1) t)
        (padBits (Nat.pair (n + 1) t) x, padBits (Nat.pair (n + 1) t) y)).toReal *
        (weight t n α : ℝ) /
        (((t + 1) * (t + 2) * (n + 1) * (n + 2) * (α + 1) * (α + 2) : ℕ) : ℝ) := by
    dsimp only [termVal]
    have hex : ∃ s', checkBad t x.length α x y s' = true := ⟨s, hx ▸ hchk⟩
    have hcond : α < x.length ∧ x.length ≤ t ∧ x.length = y.length ∧
        ∃ s', checkBad t x.length α x y s' = true := ⟨hx ▸ hα, hx ▸ hnt, hx.trans hy.symm, hex⟩
    rw [ite_eq_left_iff.mpr fun h => False.elim (h hcond), hx]
  have hlog_neg : -Real.logb 2 (μ z) ≤ -Real.logb 2 (termVal t α x y) := by
    linarith [Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hterm_pos hterm_le_μ]
  have hwpos : (0 : ℝ) < (weight t n α : ℝ) := by exact_mod_cast hweight_pos t n α
  have hden6_le : (((t + 1) * (t + 2) * (n + 1) * (n + 2) * (α + 1) * (α + 2) : ℕ) : ℝ) ≤
      ((t + 2 : ℕ) : ℝ) ^ 6 := by
    have h1 : (t + 1) * (t + 2) * (n + 1) * (n + 2) * (α + 1) * (α + 2) ≤ (t + 2) ^ 6 := by
      have ha2 : α + 2 ≤ t + 2 := by omega
      have ha1 : α + 1 ≤ t + 2 := by omega
      have hn2 : n + 2 ≤ t + 2 := by omega
      have hn1 : n + 1 ≤ t + 2 := by omega
      have ht1 : t + 1 ≤ t + 2 := by omega
      calc (t + 1) * (t + 2) * (n + 1) * (n + 2) * (α + 1) * (α + 2)
          ≤ (t + 2) * (t + 2) * (t + 2) * (t + 2) * (t + 2) * (t + 2) := by gcongr
        _ = (t + 2) ^ 6 := by ring
    exact_mod_cast h1
  have hlog_den6 :
      Real.logb 2 (((t + 1) * (t + 2) * (n + 1) * (n + 2) * (α + 1) * (α + 2) : ℕ) : ℝ) ≤
        6 * Real.logb 2 ((t + 2 : ℕ) : ℝ) := by
    have h1 := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hden6_le
    rwa [Real.logb_pow] at h1
  have hlog_term : -Real.logb 2 (termVal t α x y) ≤
      -Real.logb 2 ((pkDistQ (Nat.pair (n + 1) t)
        (padBits (Nat.pair (n + 1) t) x, padBits (Nat.pair (n + 1) t) y)).toReal) -
        Real.logb 2 (weight t n α : ℝ) + 6 * Real.logb 2 ((t + 2 : ℕ) : ℝ) := by
    rw [hterm_eq, Real.logb_div (mul_pos hqpos hwpos).ne' (by positivity),
      Real.logb_mul hqpos.ne' hwpos.ne']
    linarith
  push_cast at hlog_term ⊢
  linarith

end Papers.arxiv_2409_12744
