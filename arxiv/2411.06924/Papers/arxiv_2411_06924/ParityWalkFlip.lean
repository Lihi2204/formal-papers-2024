module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kurt Mehlhorn, "Maximizing Nash Social
   Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case", arXiv:2411.06924,
   https://arxiv.org/abs/2411.06924. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_06924.EasyAndLight
import Mathlib.Tactic.Ring

/-!
# Symmetric-Difference Stub-Pairing Construction for Parity Matching

This module proves the core existence theorem `exists_parity_matching_of_halfCount_lt` used to
establish both the repaired **Lemma `parity matching` (`main.tex:975–980`)** and the fixed-`k`
parity-matching reduction (`main.tex:1004–1009`) of Kurt Mehlhorn, *"Maximizing Nash Social
Welfare in 2-Value Instances: A Simpler Proof for the Half-Integer Case"* (`arXiv:2411.06924`).

## Main results

* `Papers.arxiv_2411_06924.exists_parity_matching_of_halfCount_lt`: given small-bundle candidates
  `A, O` with `halfCount A < halfCount O` and a light-containing `k₁ ∈ A_1`, constructs a heavy
  allocation `C` agreeing with `A` outside `N_s` and distinct `i, j ∈ (A_0 ∪ A_1) ∩ N_s` satisfying
  all fixed-`k` parity-matching degree targets.
-/

namespace Papers.arxiv_2411_06924

public section

open Cslib.GameTheory.FairDivision.Indivisible

section ParityWalkFlip

variable {n m : ℕ} {I : HalfIntInstance n m}

/-- Generic alternating-involution pigeonhole lemma: given a fixed-point-free involution `flip`
and a fixed-point-free partial involution `pairAt` on a finite type `α`, if each `v ∈ P ∪ Q` has
a unique unpaired element (`pairAt s = none`) and `Q.card < P.card`, then there is a simple
alternating walk `L` connecting an unpaired element `s₀` over `P` to a distinct unpaired element
`s₁` outside `Q`. -/
private theorem exists_unpaired_walk_not_in {α β : Type*} [Finite α]
    (flip : α → α) (hflip_inv : ∀ x, flip (flip x) = x)
    (hflip_ne : ∀ x, flip x ≠ x) (pairAt : α → Option α)
    (hpair_symm : ∀ s t, pairAt s = some t → pairAt t = some s)
    (hpair_ne : ∀ s, pairAt s ≠ some s)
    (ag : α → β) (P Q : Finset β)
    (hunique_PQ : ∀ v, v ∈ P ∨ v ∈ Q → ∃! s, ag s = v ∧ pairAt s = none)
    (hPQ_card : Q.card < P.card) :
    ∃ (s₀ s₁ : α) (L : List α) (hLp : 0 < L.length),
      pairAt s₀ = none ∧ pairAt s₁ = none ∧
      ag s₀ ∈ P ∧ ag s₁ ∉ Q ∧ s₁ ≠ s₀ ∧
      L[0]'hLp = s₀ ∧
      flip (L[L.length - 1]'(by omega)) = s₁ ∧
      (L ++ L.map flip).Nodup ∧
      (∀ r (hr : r + 1 < L.length), pairAt (flip (L[r]'(by omega))) = some (L[r + 1]'hr)) := by
  classical
  have hflip_inj : Function.Injective flip := Function.LeftInverse.injective hflip_inv
  let step : α → Option α := fun s => pairAt (flip s)
  have hstep_inj : ∀ x y z : α, step x = some z → step y = some z → x = y := fun x y z hx hy =>
    hflip_inj (Option.some.inj ((hpair_symm _ _ hx).symm.trans (hpair_symm _ _ hy)))
  have htrace : ∀ s₀ : α, pairAt s₀ = none →
      ∃ L : List α, 0 < L.length ∧
        (∀ hLp : 0 < L.length, L[0]'hLp = s₀) ∧
        (L ++ L.map flip).Nodup ∧
        (∀ r (hr : r + 1 < L.length), pairAt (flip (L[r]'(by omega))) = some (L[r + 1]'hr)) ∧
        (∀ hLl : L.length - 1 < L.length, pairAt (flip (L[L.length - 1]'hLl)) = none) := by
    intro s₀ hs₀
    have hstep_ne : ∀ x : α, step x ≠ some s₀ := fun x hx => by
      have := hpair_symm _ _ hx; rw [hs₀] at this; simp at this
    let seq : ℕ → Option α := Nat.rec (some s₀) fun _ cur => cur.bind step
    have hprev : ∀ r s, seq (r + 1) = some s → ∃ p, seq r = some p ∧ step p = some s := by
      intro r s h
      have h1 : seq (r + 1) = (seq r).bind step := rfl
      rw [h1] at h
      cases hc : seq r with
      | none => rw [hc] at h; simp at h
      | some p => rw [hc] at h; exact ⟨p, rfl, h⟩
    have hinj : ∀ p q s, seq p = some s → seq q = some s → p = q := by
      intro p; induction p with
      | zero =>
        intro q s hp hq; cases q with
        | zero => rfl
        | succ q' =>
          dsimp only [seq] at hp; injection hp with hs; subst hs
          obtain ⟨prev, _, hst⟩ := hprev q' s₀ hq; exact absurd hst (hstep_ne prev)
      | succ p' ih =>
        intro q s hp hq; cases q with
        | zero =>
          dsimp only [seq] at hq; injection hq with hs; subst hs
          obtain ⟨prev, _, hst⟩ := hprev p' s₀ hp; exact absurd hst (hstep_ne prev)
        | succ q' =>
          obtain ⟨a1, ha1, hst1⟩ := hprev p' s hp
          obtain ⟨a2, ha2, hst2⟩ := hprev q' s hq
          have := hstep_inj a1 a2 s hst1 hst2; subst this
          exact congrArg Nat.succ (ih q' a1 ha1 ha2)
    have hex_none : ∃ k : ℕ, seq k = none := by
      refine Classical.byContradiction fun hall => ?_
      push Not at hall
      obtain ⟨N, ⟨e⟩⟩ := Finite.exists_equiv_fin α
      let f : Fin (N + 1) → Fin N :=
        fun idx => e ((seq idx.1).get (Option.isSome_iff_ne_none.2 (hall idx.1)))
      have hfi : Function.Injective f := fun x y hxy => by
        have hxy' := e.injective hxy
        have hx : seq x.1 = some ((seq x.1).get (Option.isSome_iff_ne_none.2 (hall x.1))) :=
          (Option.some_get _).symm
        have hy : seq y.1 = some ((seq y.1).get (Option.isSome_iff_ne_none.2 (hall y.1))) :=
          (Option.some_get _).symm
        rw [hxy'] at hx; exact Fin.ext (hinj x.1 y.1 _ hx hy)
      have hc := Fintype.card_le_of_injective f hfi; simp at hc
    have hex_min : ∃ K : ℕ, seq K = none ∧ ∀ r < K, seq r ≠ none := by
      obtain ⟨k, hk⟩ := hex_none
      induction k using Nat.strong_induction_on with
      | ind k ih =>
        rcases Classical.em (∃ r < k, seq r = none) with hlt' | hlt'
        · obtain ⟨r, hrk, hr⟩ := hlt'; exact ih r hrk hr
        · push Not at hlt'; exact ⟨k, hk, hlt'⟩
    obtain ⟨K, hKn, hKm⟩ := hex_min
    have hKp : 0 < K := by
      by_contra h0
      have hK0 : K = 0 := by omega
      rw [hK0] at hKn; simp [seq] at hKn
    have hslt : ∀ r < K, (seq r).isSome := fun r hr => Option.isSome_iff_ne_none.2 (hKm r hr)
    let L : List α := List.ofFn fun idx : Fin K => (seq idx.1).get (hslt idx.1 idx.2)
    have hlen : L.length = K := List.length_ofFn
    have hget : ∀ r (hr : r < L.length), seq r = some (L[r]'hr) := fun r hr => by
      have h1 : L[r]'hr = (seq r).get (hslt r (hlen ▸ hr)) := by simp [L]
      rw [h1]; exact (Option.some_get _).symm
    have hget0 : L[0]'(by omega) = s₀ := by
      have := hget 0 (by omega); simp [seq] at this; exact this.symm
    have hrel : ∀ r (hr : r + 1 < L.length),
        pairAt (flip (L[r]'(by omega))) = some (L[r + 1]'hr) := by
      intro r hr
      obtain ⟨p, hp, hst⟩ := hprev r (L[r + 1]'hr) (hget (r + 1) hr)
      have heq : p = L[r]'(by omega) := Option.some.inj (hp.symm.trans (hget r (by omega)))
      subst heq; exact hst
    have hlast : pairAt (flip (L[L.length - 1]'(by omega))) = none := by
      have h1 := hget (L.length - 1) (by omega)
      have h2 : (seq (L.length - 1)).bind step = none := by
        change seq ((L.length - 1) + 1) = none
        rw [show (L.length - 1) + 1 = K by omega]; exact hKn
      rw [h1] at h2; exact h2
    have hLinj : ∀ p q (hp : p < L.length) (hq : q < L.length), L[p]'hp = L[q]'hq → p = q := by
      intro p q hp hq heq
      have h1 := hget p hp; have h2 := hget q hq; rw [heq] at h1
      exact hinj p q (L[q]'hq) h1 h2
    have hfn : ∀ d p q (hp : p < L.length) (hq : q < L.length),
        p ≤ q → q - p = d → flip (L[p]'hp) ≠ L[q]'hq := by
      intro d; induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro p q hp hq hpq hd heq
        by_cases h0 : d = 0
        · have hpq_eq : p = q := by omega
          subst hpq_eq; exact hflip_ne _ heq
        · by_cases h1 : d = 1
          · have hq_eq : q = p + 1 := by omega
            subst hq_eq
            have hst := hrel p hq; rw [heq] at hst; exact hpair_ne _ hst
          · have hst_p := hrel p (by omega)
            have hst_q := hrel (q - 1) (by omega)
            have hq_sub : q - 1 + 1 = q := by omega
            have hst_q' : pairAt (L[q]'hq) = some (flip (L[q - 1]'(by omega))) := by
              simpa [hq_sub] using hpair_symm _ _ hst_q
            rw [heq] at hst_p
            have hmid : L[p + 1]'(by omega) = flip (L[q - 1]'(by omega)) :=
              Option.some.inj (hst_p.symm.trans hst_q')
            exact ih (d - 2) (by omega) (p + 1) (q - 1) (by omega) (by omega) (by omega) (by omega)
              (by rw [hmid, hflip_inv])
    have hndL : L.Nodup := List.nodup_iff_injective_getElem.2 fun x y h =>
      Fin.ext (hLinj x.1 y.1 x.2 y.2 h)
    have hndAll : (L ++ L.map flip).Nodup := by
      rw [List.nodup_append]
      refine ⟨hndL, hndL.map hflip_inj, fun x hx y hy hxy => ?_⟩
      subst hxy
      obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨z, hz, hfz⟩ := List.mem_map.1 hy
      obtain ⟨p, hp, rfl⟩ := List.getElem_of_mem hz
      rcases le_total p q with hpq | hqp
      · exact hfn (q - p) p q hp hq hpq rfl hfz
      · exact hfn (p - q) q p hq hp hqp rfl (by rw [← hfz, hflip_inv])
    exact ⟨L, by omega, fun _ => hget0, hndAll, hrel, fun _ => hlast⟩
  have htrace_rev : ∀ (s₀ : α) (hs₀ : pairAt s₀ = none) (L : List α)
      (hLp : 0 < L.length), L[0]'hLp = s₀ →
      (∀ r (hr : r + 1 < L.length), pairAt (flip (L[r]'(by omega))) = some (L[r + 1]'hr)) →
      pairAt (flip (L[L.length - 1]'(by omega))) = none →
      ∀ (L' : List α) (hL'p : 0 < L'.length),
        L'[0]'hL'p = flip (L[L.length - 1]'(by omega)) →
        (∀ r (hr : r + 1 < L'.length), pairAt (flip (L'[r]'(by omega))) = some (L'[r + 1]'hr)) →
        pairAt (flip (L'[L'.length - 1]'(by omega))) = none →
        flip (L'[L'.length - 1]'(by omega)) = s₀ := by
    intro s₀ hs₀ L hLp hL0 hLrel hLlast L' hL'p hL'0 hL'rel hL'last
    have hmatch : ∀ t (ht : t < L.length),
        ∃ ht' : t < L'.length, L'[t]'ht' = flip (L[L.length - 1 - t]'(by omega)) := by
      intro t; induction t with
      | zero => intro _; exact ⟨hL'p, hL'0⟩
      | succ t ih =>
        intro ht
        obtain ⟨ht', hteq⟩ := ih (by omega)
        have hstep_rev : pairAt (flip (L'[t]'ht')) =
            some (flip (L[L.length - 1 - (t + 1)]'(by omega))) := by
          rw [hteq, hflip_inv]
          have h1 := hLrel (L.length - 1 - (t + 1)) (by omega)
          have hidx : L.length - 1 - (t + 1) + 1 = L.length - 1 - t := by omega
          simpa [hidx] using hpair_symm _ _ h1
        have hlt_L' : t + 1 < L'.length := by
          by_contra hge
          have hlast_t : t = L'.length - 1 := by omega
          subst hlast_t
          rw [hL'last] at hstep_rev; simp at hstep_rev
        have hnext := hL'rel t hlt_L'
        exact ⟨hlt_L', Option.some.inj (hnext.symm.trans hstep_rev)⟩
    obtain ⟨hlast_lt, hlast_eq⟩ := hmatch (L.length - 1) (by omega)
    have hlen_eq : L'.length = L.length := by
      by_contra hne
      have hgt : L.length - 1 + 1 < L'.length := by omega
      have hst := hL'rel (L.length - 1) hgt
      rw [hlast_eq, hflip_inv] at hst
      have heq0 : L[L.length - 1 - (L.length - 1)]'(by omega) = L[0]'hLp := by congr 1; omega
      rw [heq0, hL0, hs₀] at hst; simp at hst
    have hidx : L'.length - 1 = L.length - 1 := by omega
    calc flip (L'[L'.length - 1]'(by omega))
        = flip (L'[L.length - 1]'hlast_lt) := by congr 1; simp [hidx]
      _ = flip (flip (L[L.length - 1 - (L.length - 1)]'(by omega))) := by rw [hlast_eq]
      _ = L[0]'hLp := by rw [hflip_inv]; congr 1; omega
      _ = s₀ := hL0
  let Ustub := { s : α // pairAt s = none }
  let endOf : Ustub → Ustub := fun x =>
    let L := Classical.choose (htrace x.1 x.2)
    have hL := Classical.choose_spec (htrace x.1 x.2)
    have hLp : 0 < L.length := hL.1
    ⟨flip (L[L.length - 1]'(by omega)), hL.2.2.2.2 _⟩
  have hendOf_inv : ∀ x : Ustub, endOf (endOf x) = x := fun x => by
    have hL := Classical.choose_spec (htrace x.1 x.2)
    have hL' := Classical.choose_spec (htrace (endOf x).1 (endOf x).2)
    exact Subtype.ext (htrace_rev x.1 x.2 _ hL.1 (hL.2.1 hL.1) hL.2.2.2.1 (hL.2.2.2.2 _)
      _ hL'.1 (hL'.2.1 hL'.1) hL'.2.2.2.1 (hL'.2.2.2.2 _))
  have hendOf_inj : Function.Injective endOf := Function.LeftInverse.injective hendOf_inv
  let stubOfP : { v // v ∈ P } → Ustub := fun v =>
    ⟨Classical.choose (hunique_PQ v.1 (Or.inl v.2)).exists,
     (Classical.choose_spec (hunique_PQ v.1 (Or.inl v.2)).exists).2⟩
  have hstubOfP_ag (v : { v // v ∈ P }) : ag (stubOfP v).1 = v.1 :=
    (Classical.choose_spec (hunique_PQ v.1 (Or.inl v.2)).exists).1
  have hex_good : ∃ v : { v // v ∈ P }, ag (endOf (stubOfP v)).1 ∉ Q := by
    by_contra hall; push Not at hall
    let φ : { v // v ∈ P } → { w // w ∈ Q } := fun v => ⟨ag (endOf (stubOfP v)).1, hall v⟩
    have hφ_inj : Function.Injective φ := fun v₁ v₂ h => by
      have hag_eq : ag (endOf (stubOfP v₁)).1 = ag (endOf (stubOfP v₂)).1 :=
        congrArg Subtype.val h
      have hu := hunique_PQ (ag (endOf (stubOfP v₁)).1) (Or.inr (hall v₁))
      have hend_eq : endOf (stubOfP v₁) = endOf (stubOfP v₂) :=
        Subtype.ext (hu.unique ⟨rfl, (endOf (stubOfP v₁)).2⟩
          ⟨hag_eq.symm, (endOf (stubOfP v₂)).2⟩)
      have hst_eq := hendOf_inj hend_eq
      exact Subtype.ext ((hstubOfP_ag v₁).symm.trans
        ((congrArg (fun x : Ustub => ag x.1) hst_eq).trans (hstubOfP_ag v₂)))
    have hc := Fintype.card_le_of_injective φ hφ_inj
    simp only [Fintype.card_coe] at hc; omega
  obtain ⟨v₀, hv₀_notQ⟩ := hex_good
  let x₀ := stubOfP v₀
  let L := Classical.choose (htrace x₀.1 x₀.2)
  have hL := Classical.choose_spec (htrace x₀.1 x₀.2)
  have hLp : 0 < L.length := hL.1
  have hs₁_ne : (endOf x₀).1 ≠ x₀.1 := by
    intro heq
    have hval : flip (L[L.length - 1]'(by omega)) = L[0]'hLp := heq.trans (hL.2.1 hLp).symm
    have hnd := List.nodup_append.1 hL.2.2.1
    exact hnd.2.2 (L[0]'hLp) (List.getElem_mem _)
      (flip (L[L.length - 1]'(by omega)))
      (List.mem_map.2 ⟨_, List.getElem_mem _, rfl⟩) hval.symm
  exact ⟨x₀.1, (endOf x₀).1, L, hLp, x₀.2, (endOf x₀).2,
    (hstubOfP_ag v₀).symm ▸ v₀.2, hv₀_notQ, hs₁_ne, hL.2.1 hLp, rfl, hL.2.2.1, hL.2.2.2.1⟩

/-- Telescoping degree-bound lemma for flipping all heavy goods along a simple alternating stub
walk `L` from `s₀` (at `i ∈ P`) to `s₁` (at `j ∈ P ∪ S_top`): bounds `C.hdeg v` between
`HA.hdeg v` and `HO.hdeg v`, determines its parity, and enforces the `S_top` slack. -/
private theorem stub_walk_flip_deg_bounds {HA HO : HeavyAlloc I}
    (pairAt : Stub HA HO → Option (Stub HA HO))
    (hpair_agent : ∀ s t, pairAt s = some t → stubAgent t = stubAgent s)
    (hpair_symm : ∀ s t, pairAt s = some t → pairAt t = some s)
    (a o u : Fin n → ℕ)
    (hdiff : ∀ v, (a v : ℤ) - o v = (HA.hdeg v : ℤ) - HO.hdeg v)
    (P Q S_top : Finset (Fin n))
    (hu_eq : ∀ v, u v = if v ∈ P ∨ v ∈ Q then 1 else if v ∈ S_top then 2 else 0)
    (hu_top : ∀ v ∈ S_top, a v + 2 ≤ o v)
    (hTop_notP : ∀ v ∈ S_top, v ∉ P)
    (hTop_notQ : ∀ v ∈ S_top, v ∉ Q)
    (hRO_card : ∀ (v : Fin n) (F : Finset (Stub HA HO)),
      (∀ s ∈ F, stubAgent s = v ∧ s.2 = true ∧ ∃ t, pairAt s = some t ∧ t.2 = true) →
      F.card ≤ o v - a v - u v)
    (hRA_card : ∀ (v : Fin n) (F : Finset (Stub HA HO)),
      (∀ s ∈ F, stubAgent s = v ∧ s.2 = false ∧ ∃ t, pairAt s = some t ∧ t.2 = false) →
      F.card ≤ a v - o v - u v)
    (hnone_maj : ∀ s : Stub HA HO, pairAt s = none →
      if s.2 then a (stubAgent s) < o (stubAgent s)
      else o (stubAgent s) < a (stubAgent s))
    {s₀ s₁ : Stub HA HO} {L : List (Stub HA HO)} (hLp : 0 < L.length)
    (hs₀_none : pairAt s₀ = none) (hs₁_none : pairAt s₁ = none)
    (hiP : stubAgent s₀ ∈ P) (hj_PS : stubAgent s₁ ∈ P ∨ stubAgent s₁ ∈ S_top)
    (hij : stubAgent s₀ ≠ stubAgent s₁)
    (hL0 : L[0]'hLp = s₀) (hLend : flipGood (L[L.length - 1]'(by omega)) = s₁)
    (hLnd : (L ++ L.map flipGood).Nodup)
    (hLrel : ∀ r (hr : r + 1 < L.length),
      pairAt (flipGood (L[r]'(by omega))) = some (L[r + 1]'hr))
    (E : Finset { g : Fin m // I.IsHeavyGood g })
    (hE : E = (Finset.range L.length).attach.image fun r =>
      (L[r.1]'(Finset.mem_range.1 r.2)).1.1)
    (C : HeavyAlloc I)
    (hC_owner : ∀ g, C.owner g = if g ∈ E then HO.owner g else HA.owner g) :
    ∀ v : Fin n,
      (C.hdeg v % 2 =
        (if v = stubAgent s₀ ∨ v = stubAgent s₁ then (HA.hdeg v + 1) % 2 else HA.hdeg v % 2)) ∧
      (min (HA.hdeg v) (HO.hdeg v) ≤ C.hdeg v ∧ C.hdeg v ≤ max (HA.hdeg v) (HO.hdeg v)) ∧
      (v ∈ S_top → v ≠ stubAgent s₁ → C.hdeg v + 2 ≤ HO.hdeg v) ∧
      (v ∈ S_top → v = stubAgent s₁ → C.hdeg v + 1 ≤ HO.hdeg v) := by
  classical
  have hL_goods_inj : ∀ p q (hp : p < L.length) (hq : q < L.length),
      (L[p]'hp).1 = (L[q]'hq).1 → p = q := by
    intro p q hp hq heq
    have hnd := List.nodup_append.1 hLnd
    have h1 := List.nodup_iff_injective_getElem.1 hnd.1
    rcases eq_or_ne (L[p]'hp).2 (L[q]'hq).2 with hb | hb
    · exact congrArg Fin.val (@h1 ⟨p, hp⟩ ⟨q, hq⟩ (Prod.ext heq hb))
    · exfalso
      have hfg : flipGood (L[p]'hp) = L[q]'hq := by
        refine Prod.ext heq ?_
        simp only [flipGood_eq]
        cases hbp : (L[p]'hp).2 <;> cases hbq : (L[q]'hq).2
        · exact absurd (hbp.trans hbq.symm) hb
        · rfl
        · rfl
        · exact absurd (hbp.trans hbq.symm) hb
      exact hnd.2.2 (L[q]'hq) (List.getElem_mem hq) (L[q]'hq)
        (List.mem_map.2 ⟨L[p]'hp, List.getElem_mem hp, hfg⟩) rfl
  intro v
  have hsum_step : (C.hdeg v : ℤ) - HA.hdeg v =
      ∑ r ∈ (Finset.range L.length).attach,
        (stubDelta v (L[r.1]'(Finset.mem_range.1 r.2)) +
         stubDelta v (flipGood (L[r.1]'(Finset.mem_range.1 r.2)))) := by
    have hcard_int (K : HeavyAlloc I) :
        (K.hdeg v : ℤ) =
          ∑ g : { g : Fin m // I.IsHeavyGood g }, if K.owner g = v then 1 else 0 := by
      simp only [HeavyAlloc.hdeg_eq_card, Finset.card_filter, Nat.cast_sum, Nat.cast_ite,
        Nat.cast_one,
        Nat.cast_zero]
    rw [hcard_int C, hcard_int HA, ← Finset.sum_sub_distrib]
    have htz (g : { g : Fin m // I.IsHeavyGood g }) (hg : g ∉ E) :
        (if C.owner g = v then (1 : ℤ) else 0) - (if HA.owner g = v then 1 else 0) = 0 := by
      simp [hC_owner, hg]
    rw [← Finset.sum_subset (Finset.subset_univ E) (fun g _ hg => htz g hg), hE]
    have hinj : Function.Injective (fun r : { r // r ∈ Finset.range L.length } =>
        (L[r.1]'(Finset.mem_range.1 r.2)).1.1) := fun x y hxy =>
      Subtype.ext (hL_goods_inj x.1 y.1 (Finset.mem_range.1 x.2) (Finset.mem_range.1 y.2)
        (Subtype.ext hxy))
    rw [Finset.sum_image (fun x _ y _ h => hinj h)]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hgE : (L[r.1]'(Finset.mem_range.1 r.2)).1.1 ∈ E := by
      rw [hE]; exact Finset.mem_image.2 ⟨r, Finset.mem_attach _ _, rfl⟩
    simp only [hC_owner, hgE, ↓reduceIte, stubDelta_eq, flipGood_eq, stubAgent_eq]
    rcases L[r.1]'(Finset.mem_range.1 r.2) with ⟨e, b⟩
    cases b <;> simp <;> split_ifs <;> omega
  let f : ℕ → ℤ := fun r => if hr : r < L.length then stubDelta v (L[r]'hr) else 0
  let g : ℕ → ℤ := fun r => if hr : r < L.length then stubDelta v (flipGood (L[r]'hr)) else 0
  have htele : ∀ K : ℕ, 0 < K →
      ∑ r ∈ Finset.range K, (f r + g r) =
        f 0 + g (K - 1) + ∑ r ∈ Finset.range (K - 1), (g r + f (r + 1)) := by
    intro K hK; induction K with
    | zero => omega
    | succ K ih =>
      cases K with
      | zero => simp
      | succ K' =>
        have ih' := ih (by omega)
        rw [Finset.sum_range_succ, ih', show K' + 1 + 1 - 1 = K' + 1 by omega,
          Finset.sum_range_succ, show K' + 1 - 1 = K' by omega]
        ring
  have hlhs_eq : ∑ r ∈ (Finset.range L.length).attach,
      (stubDelta v (L[r.1]'(Finset.mem_range.1 r.2)) +
       stubDelta v (flipGood (L[r.1]'(Finset.mem_range.1 r.2)))) =
      ∑ r ∈ Finset.range L.length, (f r + g r) := by
    rw [← Finset.sum_attach (Finset.range L.length)]
    refine Finset.sum_congr rfl fun r _ => by simp [f, g, Finset.mem_range.1 r.2]
  have hdelta_eq : (C.hdeg v : ℤ) - HA.hdeg v =
      stubDelta v s₀ + stubDelta v s₁ +
      ∑ r ∈ Finset.range (L.length - 1),
        (if hr : r + 1 < L.length then
          stubDelta v (flipGood (L[r]'(by omega))) + stubDelta v (L[r + 1]'hr)
         else 0) := by
    rw [hsum_step, hlhs_eq, htele L.length hLp]
    have hf0 : f 0 = stubDelta v s₀ := by dsimp only [f]; rw [dite_eq_left hLp, hL0]
    have hgL : g (L.length - 1) = stubDelta v s₁ := by
      dsimp only [g]; rw [dite_eq_left (by omega : L.length - 1 < L.length), hLend]
    rw [hf0, hgL]; congr 1
    refine Finset.sum_congr rfl fun r hr => ?_
    have hr1 : r + 1 < L.length := by have := Finset.mem_range.1 hr; omega
    simp [f, g, hr1, show r < L.length by omega]
  have htrans_val (r : ℕ) (hr : r + 1 < L.length) :
      let s1 := flipGood (L[r]'(by omega))
      let s2 := L[r + 1]'hr
      (s1.2 ≠ s2.2 → stubDelta v s1 + stubDelta v s2 = 0) ∧
      (s1.2 = s2.2 → stubDelta v s1 + stubDelta v s2 =
        if stubAgent s2 = v then (if s2.2 then 2 else -2) else 0) := by
    intro s1 s2
    have hag : stubAgent s2 = stubAgent s1 := hpair_agent s1 s2 (hLrel r hr)
    constructor
    · intro hne
      simp only [stubDelta_eq, hag]
      cases h1 : s1.2 <;> cases h2 : s2.2
      · exact absurd (h1.trans h2.symm) hne
      · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
      · simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
      · exact absurd (h1.trans h2.symm) hne
    · intro heq
      simp only [stubDelta_eq, hag, heq]; split_ifs <;> omega
  let R_O := (Finset.range (L.length - 1)).filter fun r =>
    if hr : r + 1 < L.length then
      stubAgent (L[r + 1]'hr) = v ∧ (flipGood (L[r]'(by omega))).2 = true ∧ (L[r + 1]'hr).2 = true
    else False
  let R_A := (Finset.range (L.length - 1)).filter fun r =>
    if hr : r + 1 < L.length then
      stubAgent (L[r + 1]'hr) = v ∧ (flipGood (L[r]'(by omega))).2 = false ∧
        (L[r + 1]'hr).2 = false
    else False
  have hsum_trans : ∑ r ∈ Finset.range (L.length - 1),
      (if hr : r + 1 < L.length then
        stubDelta v (flipGood (L[r]'(by omega))) + stubDelta v (L[r + 1]'hr)
       else 0) = 2 * (R_O.card : ℤ) - 2 * (R_A.card : ℤ) := by
    have hcO : (R_O.card : ℤ) = ∑ r ∈ Finset.range (L.length - 1),
        if hr : r + 1 < L.length then
          if stubAgent (L[r + 1]'hr) = v ∧ (flipGood (L[r]'(by omega))).2 = true ∧
            (L[r + 1]'hr).2 = true then (1 : ℤ) else 0
        else 0 := by
      simp only [R_O, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hlt : r + 1 < L.length := by have := Finset.mem_range.1 hr; omega
      simp only [hlt, ↓reduceDIte]; split_ifs <;> simp
    have hcA : (R_A.card : ℤ) = ∑ r ∈ Finset.range (L.length - 1),
        if hr : r + 1 < L.length then
          if stubAgent (L[r + 1]'hr) = v ∧ (flipGood (L[r]'(by omega))).2 = false ∧
            (L[r + 1]'hr).2 = false then (1 : ℤ) else 0
        else 0 := by
      simp only [R_A, Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hlt : r + 1 < L.length := by have := Finset.mem_range.1 hr; omega
      simp only [hlt, ↓reduceDIte]; split_ifs <;> simp
    rw [hcO, hcA, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r hr => ?_
    have hlt : r + 1 < L.length := by have := Finset.mem_range.1 hr; omega
    rw [dite_eq_left hlt, dite_eq_left hlt, dite_eq_left hlt]
    by_cases hsame : (flipGood (L[r]'(by omega))).2 = (L[r + 1]'hlt).2
    · rw [(htrans_val r hlt).2 hsame]
      cases hb' : (L[r + 1]'hlt).2
      · simp only [hsame.trans hb', Bool.false_eq_true, and_false, and_true, ↓reduceIte]
        split_ifs <;> omega
      · simp only [hsame.trans hb', Bool.true_eq_false, and_false, and_true, ↓reduceIte]
        split_ifs <;> omega
    · rw [(htrans_val r hlt).1 hsame]
      have hf1 : ¬ ((flipGood (L[r]'(by omega))).2 = true ∧ (L[r + 1]'hlt).2 = true) :=
        fun ⟨x, y⟩ => hsame (x.trans y.symm)
      have hf2 : ¬ ((flipGood (L[r]'(by omega))).2 = false ∧ (L[r + 1]'hlt).2 = false) :=
        fun ⟨x, y⟩ => hsame (x.trans y.symm)
      simp only [hf1, hf2, and_false, ↓reduceIte, mul_zero, sub_self]
  have hR_bound (bTarget : Bool) (R : Finset ℕ)
      (hR : ∀ r ∈ R, ∃ hlt : r + 1 < L.length, stubAgent (L[r + 1]'hlt) = v ∧
        (flipGood (L[r]'(by omega))).2 = bTarget ∧ (L[r + 1]'hlt).2 = bTarget) :
      ∃ F : Finset (Stub HA HO), F.card = 2 * R.card ∧
        ∀ s ∈ F, stubAgent s = v ∧ s.2 = bTarget ∧ ∃ t, pairAt s = some t ∧ t.2 = bTarget := by
    let mkS : (r : ℕ) → r ∈ R → Bool → Stub HA HO := fun r hr b =>
      let hlt := (hR r hr).1
      if b then L[r + 1]'hlt else flipGood (L[r]'(by omega))
    have hmk_inj : ∀ r₁ hr₁ b₁ r₂ hr₂ b₂,
        mkS r₁ hr₁ b₁ = mkS r₂ hr₂ b₂ → r₁ = r₂ ∧ b₁ = b₂ := by
      intro r₁ hr₁ b₁ r₂ hr₂ b₂ heq
      have hlt₁ := (hR r₁ hr₁).1; have hlt₂ := (hR r₂ hr₂).1
      have hnd := List.nodup_append.1 hLnd
      have h1 := List.nodup_iff_injective_getElem.1 hnd.1
      cases b₁ <;> cases b₂ <;> simp only [mkS, Bool.false_eq_true, ↓reduceIte] at heq
      · exact ⟨congrArg Fin.val (@h1 ⟨r₁, by omega⟩ ⟨r₂, by omega⟩ (flipGood_injective heq)), rfl⟩
      · exact absurd heq.symm (hnd.2.2 _ (List.getElem_mem hlt₂) _
          (List.mem_map.2 ⟨_, List.getElem_mem (by omega), rfl⟩))
      · exact absurd heq (hnd.2.2 _ (List.getElem_mem hlt₁) _
          (List.mem_map.2 ⟨_, List.getElem_mem (by omega), rfl⟩))
      · have hval := congrArg Fin.val (@h1 ⟨r₁ + 1, hlt₁⟩ ⟨r₂ + 1, hlt₂⟩ heq)
        dsimp only at hval; exact ⟨by omega, rfl⟩
    let img := (Finset.univ : Finset (R ×ˢ ({false, true} : Finset Bool))).image fun x =>
      mkS x.1.1 (Finset.mem_product.1 x.2).1 x.1.2
    refine ⟨img, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (fun x y h => by
        obtain ⟨hr, hb⟩ := hmk_inj x.1.1 (Finset.mem_product.1 x.2).1 x.1.2
          y.1.1 (Finset.mem_product.1 y.2).1 y.1.2 h
        exact Subtype.ext (Prod.ext hr hb)),
        Finset.card_univ, Fintype.card_coe, Finset.card_product]
      simp [mul_comm]
    · intro s hs
      obtain ⟨⟨⟨r, b⟩, hx⟩, _, rfl⟩ := Finset.mem_image.1 hs
      have hr : r ∈ R := (Finset.mem_product.1 hx).1
      obtain ⟨hlt, hv, hf1, hf2⟩ := hR r hr
      cases b
      · simp only [mkS, Bool.false_eq_true, ↓reduceIte]
        exact ⟨(hpair_agent _ _ (hLrel r hlt)).symm.trans hv, hf1,
          L[r + 1]'hlt, hLrel r hlt, hf2⟩
      · simp only [mkS, ↓reduceIte]
        exact ⟨hv, hf2, flipGood (L[r]'(by omega)), hpair_symm _ _ (hLrel r hlt), hf1⟩
  have hRO_bound : 2 * R_O.card ≤ o v - a v - u v := by
    obtain ⟨F, hFc, hFp⟩ := hR_bound true R_O fun r hr => by
      have h1 := Finset.mem_filter.1 hr
      have hlt : r + 1 < L.length := by have := Finset.mem_range.1 h1.1; omega
      have h2 := h1.2; rw [dite_eq_left hlt] at h2; exact ⟨hlt, h2⟩
    rw [← hFc]; exact hRO_card v F hFp
  have hRA_bound : 2 * R_A.card ≤ a v - o v - u v := by
    obtain ⟨F, hFc, hFp⟩ := hR_bound false R_A fun r hr => by
      have h1 := Finset.mem_filter.1 hr
      have hlt : r + 1 < L.length := by have := Finset.mem_range.1 h1.1; omega
      have h2 := h1.2; rw [dite_eq_left hlt] at h2; exact ⟨hlt, h2⟩
    rw [← hFc]; exact hRA_card v F hFp
  rw [hsum_trans] at hdelta_eq
  have hdv := hdiff v
  have hmaj0 := hnone_maj s₀ hs₀_none
  have hmaj1 := hnone_maj s₁ hs₁_none
  by_cases hvi : v = stubAgent s₀
  · subst hvi
    have hnotTop : stubAgent s₀ ∉ S_top := fun hT => hTop_notP _ hT hiP
    have hui : u (stubAgent s₀) = 1 := by rw [hu_eq]; simp [hiP]
    have hd1 : stubDelta (stubAgent s₀) s₁ = 0 := by
      simp [stubDelta_eq, show stubAgent s₁ ≠ stubAgent s₀ from hij.symm]
    rw [hd1, add_zero] at hdelta_eq
    cases hb0 : s₀.2
    · have hsd0 : stubDelta (stubAgent s₀) s₀ = -1 := by simp [stubDelta_eq, hb0]
      rw [hsd0] at hdelta_eq
      simp only [hb0, Bool.false_eq_true, ↓reduceIte] at hmaj0
      have hRO0 : R_O.card = 0 := by omega
      refine ⟨by simp; omega, by omega, fun h => absurd h hnotTop, fun h => absurd h hnotTop⟩
    · have hsd0 : stubDelta (stubAgent s₀) s₀ = 1 := by simp [stubDelta_eq, hb0]
      rw [hsd0] at hdelta_eq
      simp only [hb0, ↓reduceIte] at hmaj0
      have hRA0 : R_A.card = 0 := by omega
      refine ⟨by simp; omega, by omega, fun h => absurd h hnotTop, fun h => absurd h hnotTop⟩
  · by_cases hvj : v = stubAgent s₁
    · subst hvj
      have hd0 : stubDelta (stubAgent s₁) s₀ = 0 := by simp [stubDelta_eq, hij]
      rw [hd0, zero_add] at hdelta_eq
      have huj : u (stubAgent s₁) = if stubAgent s₁ ∈ P then 1 else 2 := by
        rcases hj_PS with hP | hTop
        · rw [hu_eq]; simp [hP]
        · rw [hu_eq]; simp [hTop_notP _ hTop, hTop_notQ _ hTop, hTop]
      have huj_pos : 1 ≤ u (stubAgent s₁) := by split_ifs at huj <;> omega
      cases hb1 : s₁.2
      · have hsd1 : stubDelta (stubAgent s₁) s₁ = -1 := by simp [stubDelta_eq, hb1]
        rw [hsd1] at hdelta_eq
        simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hmaj1
        have hRO0 : R_O.card = 0 := by omega
        have hnotTop : stubAgent s₁ ∉ S_top := fun hT => by have := hu_top _ hT; omega
        refine ⟨by simp; omega, by omega, fun h => absurd h hnotTop, fun h => absurd h hnotTop⟩
      · have hsd1 : stubDelta (stubAgent s₁) s₁ = 1 := by simp [stubDelta_eq, hb1]
        rw [hsd1] at hdelta_eq
        simp only [hb1, ↓reduceIte] at hmaj1
        have hRA0 : R_A.card = 0 := by omega
        refine ⟨by simp; omega, by omega, fun _ hne => absurd rfl hne, fun hTop _ => ?_⟩
        have hnotP := hTop_notP _ hTop
        simp only [hnotP, ↓reduceIte] at huj
        have := hu_top _ hTop; omega
    · have hd0 : stubDelta v s₀ = 0 := by
        simp [stubDelta_eq, show stubAgent s₀ ≠ v from fun h => hvi h.symm]
      have hd1 : stubDelta v s₁ = 0 := by
        simp [stubDelta_eq, show stubAgent s₁ ≠ v from fun h => hvj h.symm]
      rw [hd0, hd1, add_zero, zero_add] at hdelta_eq
      refine ⟨by simp [hvi, hvj]; omega, by omega, fun hTop _ => ?_, fun _ h => absurd h hvj⟩
      have huv2 : u v = 2 := by rw [hu_eq]; simp [hTop_notP _ hTop, hTop_notQ _ hTop, hTop]
      have := hu_top _ hTop
      have hRA0 : R_A.card = 0 := by omega
      omega

/-- Core `P, Q, S_top` stub-pairing existence theorem: given small-bundle candidates `A, O` with
`halfCount A < halfCount O` and a fixed light-containing `k₁ ∈ A_1`, there exist distinct agents
`i, j ∈ A_0 ∪ A_1` (inside `N_s`) and a heavy allocation `C` agreeing with `A` outside `N_s` such
that:
- `C.hdeg v ∈ N_{1/2}` for all `v ∈ A_{1/2} ∪ {i, j}`;
- `C.hdeg v ∈ N_0` for all `v ∈ (A_0 ∪ {k₁}) \ {i, j}`;
- `C.hdeg v ∈ N_1` for all `v ∈ A_1 \ {i, j, k₁}`! -/
theorem exists_parity_matching_of_halfCount_lt {B A O : BundleAllocation n m} {hn : 0 < n}
    (hA : I.IsSmallBundleCandidate B hn A) (hO : I.IsSmallBundleCandidate B hn O)
    (hlt : I.halfCount B hn A < I.halfCount B hn O)
    {k₁ : Fin n} (hk₁S : k₁ ∈ I.smallAgents B hn)
    (hk₁_dv : I.doubledVal A k₁ = I.minDoubledVal B hn + 2) (hk₁_ld : 0 < I.ldeg A k₁) :
    ∃ (C : HeavyAlloc I) (i j : Fin n),
      i ≠ j ∧ i ∈ I.smallAgents B hn ∧ j ∈ I.smallAgents B hn ∧
      I.doubledVal A i ≠ I.minDoubledVal B hn + 1 ∧
      I.doubledVal A j ≠ I.minDoubledVal B hn + 1 ∧
      (∀ g : { g : Fin m // I.IsHeavyGood g },
        ((HeavyAlloc.ofBundle A hA.1).owner g ∈ I.smallAgents B hn ↔
          C.owner g ∈ I.smallAgents B hn) ∧
        ((HeavyAlloc.ofBundle A hA.1).owner g ∉ I.smallAgents B hn →
          C.owner g = (HeavyAlloc.ofBundle A hA.1).owner g)) ∧
      (∀ v ∈ I.smallAgents B hn,
        (I.doubledVal A v = I.minDoubledVal B hn + 1 ∨ v = i ∨ v = j) →
        I.PermissibleHeavy (I.minDoubledVal B hn + 1) (C.hdeg v)) ∧
      (∀ v ∈ I.smallAgents B hn,
        v ≠ i → v ≠ j → (I.doubledVal A v = I.minDoubledVal B hn ∨ v = k₁) →
        I.PermissibleHeavy (I.minDoubledVal B hn) (C.hdeg v)) ∧
      (∀ v ∈ I.smallAgents B hn,
        v ≠ i → v ≠ j → I.doubledVal A v = I.minDoubledVal B hn + 2 →
        I.PermissibleHeavy (I.minDoubledVal B hn + 2) (C.hdeg v)) := by
  classical
  set twoX := I.minDoubledVal B hn
  set S := I.smallAgents B hn
  set HA := HeavyAlloc.ofBundle A hA.1
  set HO := HeavyAlloc.ofBundle O hO.1
  have hodd : I.heavyDoubled % 2 = 1 := I.heavyDoubled_mod_two
  have hpar_dv (X : BundleAllocation n m) (v : Fin n) :
      I.doubledVal X v % 2 = I.hdeg X v % 2 := by
    have h1 : I.doubledVal X v = I.heavyDoubled * I.hdeg X v + 2 * I.ldeg X v := rfl
    have h2 : (I.heavyDoubled * I.hdeg X v) % 2 = I.hdeg X v % 2 := by
      rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod]
    omega
  have hagreeL (v : Fin n) (hv : v ∉ S) : A.bundle v = O.bundle v := by
    have hvL : v ∈ I.largeAgents B hn := by
      rw [I.mem_largeAgents]; rw [I.mem_smallAgents] at hv; omega
    exact (hA.2.1 v hvL).trans (hO.2.1 v hvL).symm
  have hdiff_in_S (e : DiffGood HA HO) : HA.owner e.1 ∈ S ∧ HO.owner e.1 ∈ S := by
    constructor
    · by_contra hnot
      have hgA : e.1.1 ∈ A.bundle (HA.owner e.1) :=
        (HeavyAlloc.ofBundle_owner_eq_iff hA.1 e.1 (HA.owner e.1)).1 rfl
      have hgO : e.1.1 ∈ O.bundle (HA.owner e.1) := (hagreeL (HA.owner e.1) hnot) ▸ hgA
      exact e.2 ((HeavyAlloc.ofBundle_owner_eq_iff hO.1 e.1 (HA.owner e.1)).2 hgO).symm
    · by_contra hnot
      have hgO : e.1.1 ∈ O.bundle (HO.owner e.1) :=
        (HeavyAlloc.ofBundle_owner_eq_iff hO.1 e.1 (HO.owner e.1)).1 rfl
      have hgA : e.1.1 ∈ A.bundle (HO.owner e.1) := (hagreeL (HO.owner e.1) hnot).symm ▸ hgO
      exact e.2 ((HeavyAlloc.ofBundle_owner_eq_iff hA.1 e.1 (HO.owner e.1)).2 hgA)
  -- Define pairwise disjoint sets `P`, `Q`, `S_top` inside `S`.
  let P := S.filter fun v => I.doubledVal O v = twoX + 1 ∧ I.doubledVal A v ≠ twoX + 1
  let Q := S.filter fun v => I.doubledVal A v = twoX + 1 ∧ I.doubledVal O v ≠ twoX + 1
  let S_top := S.filter fun v =>
    (I.doubledVal A v = twoX ∨ v = k₁) ∧
    I.doubledVal O v ≠ twoX + 1 ∧
    I.hdeg O v * I.heavyDoubled = twoX + 2
  have hPQ_card : Q.card < P.card := by
    let Sh := S.filter fun v => I.doubledVal A v = twoX + 1 ∧ I.doubledVal O v = twoX + 1
    have hA_split : S.filter (fun v => I.doubledVal A v = twoX + 1) = Q ∪ Sh := by
      ext v; simp only [Q, Sh, Finset.mem_union, Finset.mem_filter]; tauto
    have hO_split : S.filter (fun v => I.doubledVal O v = twoX + 1) = P ∪ Sh := by
      ext v; simp only [P, Sh, Finset.mem_union, Finset.mem_filter]; tauto
    have hQSh : Disjoint Q Sh := Finset.disjoint_left.2 fun v h1 h2 =>
      (Finset.mem_filter.1 h1).2.2 (Finset.mem_filter.1 h2).2.2
    have hPSh : Disjoint P Sh := Finset.disjoint_left.2 fun v h1 h2 =>
      (Finset.mem_filter.1 h1).2.2 (Finset.mem_filter.1 h2).2.1
    change (S.filter fun v => I.doubledVal A v = twoX + 1).card <
      (S.filter fun v => I.doubledVal O v = twoX + 1).card at hlt
    rw [hA_split, hO_split, Finset.card_union_of_disjoint hQSh,
      Finset.card_union_of_disjoint hPSh] at hlt
    omega
  -- Enumerate `DiffGood HA HO` stubs at each agent `v`.
  let S₁ (v : Fin n) := { e : DiffGood HA HO // HA.owner e.1 = v }
  let S₂ (v : Fin n) := { e : DiffGood HA HO // HO.owner e.1 = v }
  let a (v : Fin n) : ℕ := Fintype.card (S₁ v)
  let o (v : Fin n) : ℕ := Fintype.card (S₂ v)
  let e₁ (v : Fin n) : S₁ v ≃ Fin (a v) := Fintype.equivFin (S₁ v)
  let e₂ (v : Fin n) : S₂ v ≃ Fin (o v) := Fintype.equivFin (S₂ v)
  have hdiff (v : Fin n) : (a v : ℤ) - o v = (HA.hdeg v : ℤ) - HO.hdeg v := by
    have hcard (K₁ K₂ : HeavyAlloc I) :
        let c1 := (Finset.univ.filter fun e : DiffGood K₁ K₂ => K₁.owner e.1 = v).card
        let c2 := (Finset.univ.filter fun e : DiffGood K₁ K₂ => K₂.owner e.1 = v).card
        (c1 : ℤ) - c2 = (K₁.hdeg v : ℤ) - K₂.hdeg v := by
      intro c1 c2
      let sh := (Finset.univ.filter fun g : { g : Fin m // I.IsHeavyGood g } =>
        K₁.owner g = v ∧ K₂.owner g = v).card
      have h1 : K₁.hdeg v = c1 + sh := by
        have hsp : Finset.univ.filter (fun g : { g : Fin m // I.IsHeavyGood g } => K₁.owner g = v) =
            (Finset.univ.filter fun g => K₁.owner g = v ∧ K₁.owner g ≠ K₂.owner g) ∪
            (Finset.univ.filter fun g => K₁.owner g = v ∧ K₂.owner g = v) := by
          ext g; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : K₁.owner g = K₂.owner g
          · exact ⟨fun h1 => Or.inr ⟨h1, h ▸ h1⟩, fun h1 => h1.elim (·.1) (·.1)⟩
          · exact ⟨fun h1 => Or.inl ⟨h1, h⟩, fun h1 => h1.elim (·.1) (·.1)⟩
        have hd : Disjoint
            (Finset.univ.filter fun g : { g : Fin m // I.IsHeavyGood g } =>
              K₁.owner g = v ∧ K₁.owner g ≠ K₂.owner g)
            (Finset.univ.filter fun g => K₁.owner g = v ∧ K₂.owner g = v) :=
          Finset.disjoint_left.2 fun g h1 h2 =>
            (Finset.mem_filter.1 h1).2.2
              ((Finset.mem_filter.1 h2).2.1.trans (Finset.mem_filter.1 h2).2.2.symm)
        have hbij : c1 = (Finset.univ.filter fun g : { g : Fin m // I.IsHeavyGood g } =>
            K₁.owner g = v ∧ K₁.owner g ≠ K₂.owner g).card :=
          Finset.card_bij (fun e _ => e.1)
            (fun e he => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2, e.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun g hg => ⟨⟨g, (Finset.mem_filter.1 hg).2.2⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hg).2.1⟩, rfl⟩)
        rw [HeavyAlloc.hdeg_eq_card, hsp, Finset.card_union_of_disjoint hd, hbij]
      have h2 : K₂.hdeg v = c2 + sh := by
        have hsp : Finset.univ.filter (fun g : { g : Fin m // I.IsHeavyGood g } => K₂.owner g = v) =
            (Finset.univ.filter fun g => K₂.owner g = v ∧ K₁.owner g ≠ K₂.owner g) ∪
            (Finset.univ.filter fun g => K₁.owner g = v ∧ K₂.owner g = v) := by
          ext g; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h : K₁.owner g = K₂.owner g
          · exact ⟨fun h2 => Or.inr ⟨h.trans h2, h2⟩, fun h2 => h2.elim (·.1) (·.2)⟩
          · exact ⟨fun h2 => Or.inl ⟨h2, h⟩, fun h2 => h2.elim (·.1) (·.2)⟩
        have hd : Disjoint
            (Finset.univ.filter fun g : { g : Fin m // I.IsHeavyGood g } =>
              K₂.owner g = v ∧ K₁.owner g ≠ K₂.owner g)
            (Finset.univ.filter fun g => K₁.owner g = v ∧ K₂.owner g = v) :=
          Finset.disjoint_left.2 fun g h1 h2 =>
            (Finset.mem_filter.1 h1).2.2
              ((Finset.mem_filter.1 h2).2.1.trans (Finset.mem_filter.1 h2).2.2.symm)
        have hbij : c2 = (Finset.univ.filter fun g : { g : Fin m // I.IsHeavyGood g } =>
            K₂.owner g = v ∧ K₁.owner g ≠ K₂.owner g).card :=
          Finset.card_bij (fun e _ => e.1)
            (fun e he => Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 he).2, e.2⟩)
            (fun _ _ _ _ h => Subtype.ext h)
            (fun g hg => ⟨⟨g, (Finset.mem_filter.1 hg).2.2⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hg).2.1⟩, rfl⟩)
        rw [HeavyAlloc.hdeg_eq_card, hsp, Finset.card_union_of_disjoint hd, hbij]
      omega
    have ha : a v = (Finset.univ.filter fun e : DiffGood HA HO => HA.owner e.1 = v).card := by
      dsimp only [a, S₁]; rw [Fintype.card_subtype]
    have ho : o v = (Finset.univ.filter fun e : DiffGood HA HO => HO.owner e.1 = v).card := by
      dsimp only [o, S₂]; rw [Fintype.card_subtype]
    rw [ha, ho]; exact hcard HA HO
  -- Number of unpaired excess stubs `u(v)` at each agent `v`:
  -- `1` if `v ∈ P ∪ Q`, `2` if `v ∈ S_top`, `0` otherwise!
  let u (v : Fin n) : ℕ := if v ∈ P ∨ v ∈ Q then 1 else if v ∈ S_top then 2 else 0
  have hu_props (v : Fin n) :
      u v ≤ (max (a v) (o v) - min (a v) (o v)) ∧
      ((max (a v) (o v) - min (a v) (o v)) - u v) % 2 = 0 ∧
      (v ∈ S_top → a v + 2 ≤ o v) := by
    have hdv := hdiff v
    have hha : HA.hdeg v = I.hdeg A v := HeavyAlloc.ofBundle_hdeg hA.1 v
    have hho : HO.hdeg v = I.hdeg O v := HeavyAlloc.ofBundle_hdeg hO.1 v
    have hparA := hpar_dv A v; have hparO := hpar_dv O v
    by_cases hvPQ : v ∈ P ∨ v ∈ Q
    · have hne_par : I.hdeg A v % 2 ≠ I.hdeg O v % 2 := by
        rcases hvPQ with hP | hQ
        · have hvS := (Finset.mem_filter.1 hP).1
          have ⟨hO1, hAn1⟩ := (Finset.mem_filter.1 hP).2
          have hAR := hA.2.2 v hvS; omega
        · have hvS := (Finset.mem_filter.1 hQ).1
          have ⟨hA1, hOn1⟩ := (Finset.mem_filter.1 hQ).2
          have hOR := hO.2.2 v hvS; omega
      have hnotTop : v ∉ S_top := by
        intro hT
        rcases hvPQ with hP | hQ
        · exact (Finset.mem_filter.1 hT).2.2.1 (Finset.mem_filter.1 hP).2.1
        · rcases (Finset.mem_filter.1 hT).2.1 with h0 | rfl
          · have := (Finset.mem_filter.1 hQ).2.1; omega
          · have := (Finset.mem_filter.1 hQ).2.1; omega
      refine ⟨?_, ?_, fun h => absurd h hnotTop⟩ <;> simp only [u, hvPQ, ↓reduceIte] <;> omega
    · have heq_par : I.hdeg A v % 2 = I.hdeg O v % 2 := by
        by_cases hvS : v ∈ S
        · have hAR := hA.2.2 v hvS; have hOR := hO.2.2 v hvS
          have h1 : ¬ (I.doubledVal O v = twoX + 1 ∧ I.doubledVal A v ≠ twoX + 1) :=
            fun h => hvPQ (Or.inl (Finset.mem_filter.2 ⟨hvS, h⟩))
          have h2 : ¬ (I.doubledVal A v = twoX + 1 ∧ I.doubledVal O v ≠ twoX + 1) :=
            fun h => hvPQ (Or.inr (Finset.mem_filter.2 ⟨hvS, h⟩))
          omega
        · have heq := hagreeL v hvS
          simp [HalfIntInstance.hdeg_eq_card, heq]
      by_cases hvTop : v ∈ S_top
      · have hA_le : I.hdeg A v * I.heavyDoubled ≤ twoX := by
          rcases (Finset.mem_filter.1 hvTop).2.1 with h0 | hvk
          · have h1 : I.doubledVal A v = I.heavyDoubled * I.hdeg A v + 2 * I.ldeg A v := rfl
            rw [mul_comm]; omega
          · rw [hvk]
            have h1 : I.doubledVal A k₁ = I.heavyDoubled * I.hdeg A k₁ + 2 * I.ldeg A k₁ := rfl
            rw [mul_comm]; omega
        have hO_eq : I.hdeg O v * I.heavyDoubled = twoX + 2 := (Finset.mem_filter.1 hvTop).2.2.2
        have hlt_AO : I.hdeg A v < I.hdeg O v := by
          by_contra hge
          have hmul := Nat.mul_le_mul_right I.heavyDoubled (show I.hdeg O v ≤ I.hdeg A v by omega)
          omega
        refine ⟨?_, ?_, fun _ => by omega⟩ <;> simp only [u, hvPQ, hvTop, ↓reduceIte] <;> omega
      · refine ⟨?_, ?_, fun h => absurd h hvTop⟩ <;> simp only [u, hvPQ, hvTop,
        ↓reduceIte] <;> omega
  -- Define the partial involution `pairAt` leaving the first `u v` excess stubs unpaired at `v`!
  let pairAt : Stub HA HO → Option (Stub HA HO) := fun s =>
    match s with
    | (e, false) =>
      let v := HA.owner e.1
      let k := min (a v) (o v)
      let idx := (e₁ v ⟨e, rfl⟩).1
      if h : idx < k then
        some (((e₂ v).symm ⟨idx, lt_of_lt_of_le h (min_le_right _ _)⟩).1, true)
      else if h2 : idx < k + u v then none
      else
        have hpar_v : (a v - k - u v) % 2 = 0 := by
          have := (hu_props v).2.1; have := (e₁ v ⟨e, rfl⟩).2; omega
        have hidx_lt : idx < a v := (e₁ v ⟨e, rfl⟩).2
        if hev : (idx - (k + u v)) % 2 = 0 then
          some (((e₁ v).symm ⟨idx + 1, by omega⟩).1, false)
        else
          some (((e₁ v).symm ⟨idx - 1, by omega⟩).1, false)
    | (e, true) =>
      let v := HO.owner e.1
      let k := min (a v) (o v)
      let idx := (e₂ v ⟨e, rfl⟩).1
      if h : idx < k then
        some (((e₁ v).symm ⟨idx, lt_of_lt_of_le h (min_le_left _ _)⟩).1, false)
      else if h2 : idx < k + u v then none
      else
        have hpar_v : (o v - k - u v) % 2 = 0 := by
          have := (hu_props v).2.1; have := (e₂ v ⟨e, rfl⟩).2; omega
        have hidx_lt : idx < o v := (e₂ v ⟨e, rfl⟩).2
        if hev : (idx - (k + u v)) % 2 = 0 then
          some (((e₂ v).symm ⟨idx + 1, by omega⟩).1, true)
        else
          some (((e₂ v).symm ⟨idx - 1, by omega⟩).1, true)
  -- Index-transport helpers for `e₁` and `e₂`.
  have he1_val : ∀ (v : Fin n) (k : Fin (a v)),
      (e₁ (HA.owner ((e₁ v).symm k).1.1) ⟨((e₁ v).symm k).1, rfl⟩).1 = k.1 := by
    intro v k; generalize hx : (e₁ v).symm k = x; rcases x with ⟨e, he⟩
    dsimp only at he ⊢; subst he
    exact congrArg Fin.val ((Equiv.eq_symm_apply (e₁ (HA.owner e.1))).1 hx.symm)
  have he2_val : ∀ (v : Fin n) (k : Fin (o v)),
      (e₂ (HO.owner ((e₂ v).symm k).1.1) ⟨((e₂ v).symm k).1, rfl⟩).1 = k.1 := by
    intro v k; generalize hx : (e₂ v).symm k = x; rcases x with ⟨e, he⟩
    dsimp only at he ⊢; subst he
    exact congrArg Fin.val ((Equiv.eq_symm_apply (e₂ (HO.owner e.1))).1 hx.symm)
  have he1_symm_eq : ∀ (v w : Fin n) (hvw : w = v) (k : Fin (a w)) (e : DiffGood HA HO)
      (he : HA.owner e.1 = v), k.1 = (e₁ v ⟨e, he⟩).1 → ((e₁ w).symm k).1 = e := by
    intro v w hvw k e he hk; subst hvw
    rw [show k = e₁ w ⟨e, he⟩ from Fin.ext hk, Equiv.symm_apply_apply]
  have he2_symm_eq : ∀ (v w : Fin n) (hvw : w = v) (k : Fin (o w)) (e : DiffGood HA HO)
      (he : HO.owner e.1 = v), k.1 = (e₂ v ⟨e, he⟩).1 → ((e₂ w).symm k).1 = e := by
    intro v w hvw k e he hk; subst hvw
    rw [show k = e₂ w ⟨e, he⟩ from Fin.ext hk, Equiv.symm_apply_apply]
  -- Core properties of `pairAt`: same agent, involution, no fixed points.
  have hpair_agent : ∀ s t : Stub HA HO, pairAt s = some t → stubAgent t = stubAgent s := by
    rintro ⟨e, b⟩ t hst; cases b
    · dsimp only [pairAt] at hst; split_ifs at hst with h1 h2 h3
      · injection hst with ht; subst ht; simpa [stubAgent_eq] using ((e₂ (HA.owner e.1)).symm _).2
      · injection hst with ht; subst ht; simpa [stubAgent_eq] using ((e₁ (HA.owner e.1)).symm _).2
      · injection hst with ht; subst ht; simpa [stubAgent_eq] using ((e₁ (HA.owner e.1)).symm _).2
    · dsimp only [pairAt] at hst; split_ifs at hst with h1 h2 h3
      · injection hst with ht; subst ht; simpa [stubAgent_eq] using ((e₁ (HO.owner e.1)).symm _).2
      · injection hst with ht; subst ht; simpa [stubAgent_eq] using ((e₂ (HO.owner e.1)).symm _).2
      · injection hst with ht; subst ht; simpa [stubAgent_eq] using ((e₂ (HO.owner e.1)).symm _).2
  have hpair_symm : ∀ s t : Stub HA HO, pairAt s = some t → pairAt t = some s := by
    rintro ⟨e, b⟩ t hst; cases b
    · dsimp only [pairAt] at hst; split_ifs at hst with h1 h2 h3
      · injection hst with ht; subst ht
        let k : Fin (o (HA.owner e.1)) :=
          ⟨(e₁ (HA.owner e.1) ⟨e, rfl⟩).1, lt_of_lt_of_le h1 (min_le_right _ _)⟩
        have hxv := ((e₂ (HA.owner e.1)).symm k).2
        have hidx2 := he2_val (HA.owner e.1) k
        have h1' : (e₂ (HO.owner ((e₂ (HA.owner e.1)).symm k).1.1)
            ⟨((e₂ (HA.owner e.1)).symm k).1, rfl⟩).1 <
            min (a (HO.owner ((e₂ (HA.owner e.1)).symm k).1.1))
                (o (HO.owner ((e₂ (HA.owner e.1)).symm k).1.1)) := by rw [hidx2, hxv]; exact h1
        dsimp only [pairAt]; rw [dite_eq_left h1']
        congr 1; exact Prod.ext (he1_symm_eq (HA.owner e.1) _ hxv _ e rfl hidx2) rfl
      · injection hst with ht; subst ht
        have hpar_v : (a (HA.owner e.1) - min (a (HA.owner e.1)) (o (HA.owner e.1)) -
            u (HA.owner e.1)) % 2 = 0 := by
          have := (hu_props (HA.owner e.1)).2.1; have := (e₁ (HA.owner e.1) ⟨e, rfl⟩).2; omega
        have hidx_lt := (e₁ (HA.owner e.1) ⟨e, rfl⟩).2
        let k : Fin (a (HA.owner e.1)) := ⟨(e₁ (HA.owner e.1) ⟨e, rfl⟩).1 + 1, by omega⟩
        have hxv := ((e₁ (HA.owner e.1)).symm k).2
        have hidx2 := he1_val (HA.owner e.1) k
        have hn1 : ¬ (e₁ (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1)
            ⟨((e₁ (HA.owner e.1)).symm k).1, rfl⟩).1 <
            min (a (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1))
                (o (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1)) := by
          rw [hidx2, hxv]; dsimp only [k]; omega
        have hn2 : ¬ (e₁ (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1)
            ⟨((e₁ (HA.owner e.1)).symm k).1, rfl⟩).1 <
            min (a (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1))
                (o (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1)) +
              u (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1) := by
          rw [hidx2, hxv]; dsimp only [k]; omega
        have hn3 : ¬ ((e₁ (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1)
            ⟨((e₁ (HA.owner e.1)).symm k).1, rfl⟩).1 -
            (min (a (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1))
                 (o (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1)) +
              u (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1))) % 2 = 0 := by
          rw [hidx2, hxv]; dsimp only [k]; omega
        dsimp only [pairAt]; rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_right hn3]
        congr 1; exact Prod.ext (he1_symm_eq (HA.owner e.1) _ hxv _ e rfl
          (by dsimp only [k] at hidx2; dsimp only; omega)) rfl
      · injection hst with ht; subst ht
        have hpar_v : (a (HA.owner e.1) - min (a (HA.owner e.1)) (o (HA.owner e.1)) -
            u (HA.owner e.1)) % 2 = 0 := by
          have := (hu_props (HA.owner e.1)).2.1; have := (e₁ (HA.owner e.1) ⟨e, rfl⟩).2; omega
        have hidx_lt := (e₁ (HA.owner e.1) ⟨e, rfl⟩).2
        let k : Fin (a (HA.owner e.1)) := ⟨(e₁ (HA.owner e.1) ⟨e, rfl⟩).1 - 1, by omega⟩
        have hxv := ((e₁ (HA.owner e.1)).symm k).2
        have hidx2 := he1_val (HA.owner e.1) k
        have hn1 : ¬ (e₁ (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1)
            ⟨((e₁ (HA.owner e.1)).symm k).1, rfl⟩).1 <
            min (a (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1))
                (o (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1)) := by
          rw [hidx2, hxv]; dsimp only [k]; omega
        have hn2 : ¬ (e₁ (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1)
            ⟨((e₁ (HA.owner e.1)).symm k).1, rfl⟩).1 <
            min (a (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1))
                (o (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1)) +
              u (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1) := by
          rw [hidx2, hxv]; dsimp only [k]; omega
        have h3' : ((e₁ (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1)
            ⟨((e₁ (HA.owner e.1)).symm k).1, rfl⟩).1 -
            (min (a (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1))
                 (o (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1)) +
              u (HA.owner ((e₁ (HA.owner e.1)).symm k).1.1))) % 2 = 0 := by
          rw [hidx2, hxv]; dsimp only [k]; omega
        dsimp only [pairAt]; rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_left h3']
        congr 1; exact Prod.ext (he1_symm_eq (HA.owner e.1) _ hxv _ e rfl
          (by dsimp only [k] at hidx2; dsimp only; rw [hidx2]; omega)) rfl
    · dsimp only [pairAt] at hst; split_ifs at hst with h1 h2 h3
      · injection hst with ht; subst ht
        let k : Fin (a (HO.owner e.1)) :=
          ⟨(e₂ (HO.owner e.1) ⟨e, rfl⟩).1, lt_of_lt_of_le h1 (min_le_left _ _)⟩
        have hxv := ((e₁ (HO.owner e.1)).symm k).2
        have hidx2 := he1_val (HO.owner e.1) k
        have h1' : (e₁ (HA.owner ((e₁ (HO.owner e.1)).symm k).1.1)
            ⟨((e₁ (HO.owner e.1)).symm k).1, rfl⟩).1 <
            min (a (HA.owner ((e₁ (HO.owner e.1)).symm k).1.1))
                (o (HA.owner ((e₁ (HO.owner e.1)).symm k).1.1)) := by rw [hidx2, hxv]; exact h1
        dsimp only [pairAt]; rw [dite_eq_left h1']
        congr 1; exact Prod.ext (he2_symm_eq (HO.owner e.1) _ hxv _ e rfl hidx2) rfl
      · injection hst with ht; subst ht
        have hpar_v : (o (HO.owner e.1) - min (a (HO.owner e.1)) (o (HO.owner e.1)) -
            u (HO.owner e.1)) % 2 = 0 := by
          have := (hu_props (HO.owner e.1)).2.1; have := (e₂ (HO.owner e.1) ⟨e, rfl⟩).2; omega
        have hidx_lt := (e₂ (HO.owner e.1) ⟨e, rfl⟩).2
        let k : Fin (o (HO.owner e.1)) := ⟨(e₂ (HO.owner e.1) ⟨e, rfl⟩).1 + 1, by omega⟩
        have hxv := ((e₂ (HO.owner e.1)).symm k).2
        have hidx2 := he2_val (HO.owner e.1) k
        have hn1 : ¬ (e₂ (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1)
            ⟨((e₂ (HO.owner e.1)).symm k).1, rfl⟩).1 <
            min (a (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1))
                (o (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1)) := by
          rw [hidx2, hxv]; dsimp only [k]; omega
        have hn2 : ¬ (e₂ (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1)
            ⟨((e₂ (HO.owner e.1)).symm k).1, rfl⟩).1 <
            min (a (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1))
                (o (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1)) +
              u (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1) := by
          rw [hidx2, hxv]; dsimp only [k]; omega
        have hn3 : ¬ ((e₂ (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1)
            ⟨((e₂ (HO.owner e.1)).symm k).1, rfl⟩).1 -
            (min (a (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1))
                 (o (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1)) +
              u (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1))) % 2 = 0 := by
          rw [hidx2, hxv]; dsimp only [k]; omega
        dsimp only [pairAt]; rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_right hn3]
        congr 1; exact Prod.ext (he2_symm_eq (HO.owner e.1) _ hxv _ e rfl
          (by dsimp only [k] at hidx2; dsimp only; omega)) rfl
      · injection hst with ht; subst ht
        have hpar_v : (o (HO.owner e.1) - min (a (HO.owner e.1)) (o (HO.owner e.1)) -
            u (HO.owner e.1)) % 2 = 0 := by
          have := (hu_props (HO.owner e.1)).2.1; have := (e₂ (HO.owner e.1) ⟨e, rfl⟩).2; omega
        have hidx_lt := (e₂ (HO.owner e.1) ⟨e, rfl⟩).2
        let k : Fin (o (HO.owner e.1)) := ⟨(e₂ (HO.owner e.1) ⟨e, rfl⟩).1 - 1, by omega⟩
        have hxv := ((e₂ (HO.owner e.1)).symm k).2
        have hidx2 := he2_val (HO.owner e.1) k
        have hn1 : ¬ (e₂ (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1)
            ⟨((e₂ (HO.owner e.1)).symm k).1, rfl⟩).1 <
            min (a (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1))
                (o (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1)) := by
          rw [hidx2, hxv]; dsimp only [k]; omega
        have hn2 : ¬ (e₂ (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1)
            ⟨((e₂ (HO.owner e.1)).symm k).1, rfl⟩).1 <
            min (a (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1))
                (o (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1)) +
              u (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1) := by
          rw [hidx2, hxv]; dsimp only [k]; omega
        have h3' : ((e₂ (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1)
            ⟨((e₂ (HO.owner e.1)).symm k).1, rfl⟩).1 -
            (min (a (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1))
                 (o (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1)) +
              u (HO.owner ((e₂ (HO.owner e.1)).symm k).1.1))) % 2 = 0 := by
          rw [hidx2, hxv]; dsimp only [k]; omega
        dsimp only [pairAt]; rw [dite_eq_right hn1, dite_eq_right hn2, dite_eq_left h3']
        congr 1; exact Prod.ext (he2_symm_eq (HO.owner e.1) _ hxv _ e rfl
          (by dsimp only [k] at hidx2; dsimp only; rw [hidx2]; omega)) rfl
  have hpair_ne_self : ∀ s : Stub HA HO, pairAt s ≠ some s := by
    rintro ⟨e, b⟩ h; cases b
    · dsimp only [pairAt] at h; split_ifs at h with h1 h2 h3
      · simp at h
      · injection h with h'; have hidx := congrArg (fun x => (e₁ (HA.owner e.1) x).1)
          (Subtype.ext (congrArg Prod.fst h') : ((e₁ (HA.owner e.1)).symm _) = ⟨e, rfl⟩)
        simp at hidx
      · injection h with h'; have hidx := congrArg (fun x => (e₁ (HA.owner e.1) x).1)
          (Subtype.ext (congrArg Prod.fst h') : ((e₁ (HA.owner e.1)).symm _) = ⟨e, rfl⟩)
        simp at hidx; omega
    · dsimp only [pairAt] at h; split_ifs at h with h1 h2 h3
      · simp at h
      · injection h with h'; have hidx := congrArg (fun x => (e₂ (HO.owner e.1) x).1)
          (Subtype.ext (congrArg Prod.fst h') : ((e₂ (HO.owner e.1)).symm _) = ⟨e, rfl⟩)
        simp at hidx
      · injection h with h'; have hidx := congrArg (fun x => (e₂ (HO.owner e.1) x).1)
          (Subtype.ext (congrArg Prod.fst h') : ((e₂ (HO.owner e.1)).symm _) = ⟨e, rfl⟩)
        simp at hidx; omega
  -- Unpaired stubs `U_stub := {s | pairAt s = none}`: every `s ∈ U_stub` has `stubAgent s ∈ P ∪ Q ∪
  -- S_top`.
  have hnone_mem : ∀ s : Stub HA HO, pairAt s = none →
      stubAgent s ∈ P ∨ stubAgent s ∈ Q ∨ stubAgent s ∈ S_top := by
    rintro ⟨e, b⟩ hn; cases b
    · dsimp only [pairAt] at hn; split_ifs at hn with h1 h2 h3
      have hupos : 0 < u (HA.owner e.1) := by omega
      dsimp only [u] at hupos
      split_ifs at hupos with hPQ hTop
      · rcases hPQ with hP | hQ
        · exact Or.inl hP
        · exact Or.inr (Or.inl hQ)
      · exact Or.inr (Or.inr hTop)
      · omega
    · dsimp only [pairAt] at hn; split_ifs at hn with h1 h2 h3
      have hupos : 0 < u (HO.owner e.1) := by omega
      dsimp only [u] at hupos
      split_ifs at hupos with hPQ hTop
      · rcases hPQ with hP | hQ
        · exact Or.inl hP
        · exact Or.inr (Or.inl hQ)
      · exact Or.inr (Or.inr hTop)
      · omega
  -- Every `v ∈ P ∪ Q` has a UNIQUE unpaired stub!
  have hunique_PQ : ∀ v, (v ∈ P ∨ v ∈ Q) →
      ∃! s : Stub HA HO, stubAgent s = v ∧ pairAt s = none := by
    intro v hvPQ
    have huv : u v = 1 := by simp [u, hvPQ]
    have hgap := (hu_props v).1
    rcases lt_or_gt_of_ne (by omega : a v ≠ o v) with hlt | hgt
    · let k : Fin (o v) := ⟨a v, hlt⟩
      let s₀ : Stub HA HO := (((e₂ v).symm k).1, true)
      have hs₀_ag : stubAgent s₀ = v := ((e₂ v).symm k).2
      have hs₀_none : pairAt s₀ = none := by
        dsimp only [pairAt, s₀]
        have hxv := ((e₂ v).symm k).2
        have hidx := he2_val v k
        have hn1 : ¬ (e₂ (HO.owner ((e₂ v).symm k).1.1) ⟨((e₂ v).symm k).1, rfl⟩).1 <
            min (a (HO.owner ((e₂ v).symm k).1.1)) (o (HO.owner ((e₂ v).symm k).1.1)) := by
          rw [hidx, hxv]; dsimp only [k]; omega
        have h2 : (e₂ (HO.owner ((e₂ v).symm k).1.1) ⟨((e₂ v).symm k).1, rfl⟩).1 <
            min (a (HO.owner ((e₂ v).symm k).1.1)) (o (HO.owner ((e₂ v).symm k).1.1)) +
              u (HO.owner ((e₂ v).symm k).1.1) := by
          rw [hidx, hxv]; dsimp only [k]; omega
        rw [dite_eq_right hn1, dite_eq_left h2]
      refine ⟨s₀, ⟨hs₀_ag, hs₀_none⟩, ?_⟩
      rintro ⟨e, b⟩ ⟨hag, hnone⟩
      cases b
      · exfalso; dsimp only [pairAt] at hnone; split_ifs at hnone with h1 h2 h3
        have hv' : HA.owner e.1 = v := hag
        subst hv'
        have := (e₁ (HA.owner e.1) ⟨e, rfl⟩).2; omega
      · dsimp only [pairAt] at hnone; split_ifs at hnone with h1 h2 h3
        have hv' : HO.owner e.1 = v := hag
        have hidx_eq : (e₂ v ⟨e, hv'⟩).1 = a v := by subst hv'; omega
        exact Prod.ext (he2_symm_eq v v rfl k e hv' (by dsimp only [k]; omega)).symm rfl
    · let k : Fin (a v) := ⟨o v, hgt⟩
      let s₀ : Stub HA HO := (((e₁ v).symm k).1, false)
      have hs₀_ag : stubAgent s₀ = v := ((e₁ v).symm k).2
      have hs₀_none : pairAt s₀ = none := by
        dsimp only [pairAt, s₀]
        have hxv := ((e₁ v).symm k).2
        have hidx := he1_val v k
        have hn1 : ¬ (e₁ (HA.owner ((e₁ v).symm k).1.1) ⟨((e₁ v).symm k).1, rfl⟩).1 <
            min (a (HA.owner ((e₁ v).symm k).1.1)) (o (HA.owner ((e₁ v).symm k).1.1)) := by
          rw [hidx, hxv]; dsimp only [k]; omega
        have h2 : (e₁ (HA.owner ((e₁ v).symm k).1.1) ⟨((e₁ v).symm k).1, rfl⟩).1 <
            min (a (HA.owner ((e₁ v).symm k).1.1)) (o (HA.owner ((e₁ v).symm k).1.1)) +
              u (HA.owner ((e₁ v).symm k).1.1) := by
          rw [hidx, hxv]; dsimp only [k]; omega
        rw [dite_eq_right hn1, dite_eq_left h2]
      refine ⟨s₀, ⟨hs₀_ag, hs₀_none⟩, ?_⟩
      rintro ⟨e, b⟩ ⟨hag, hnone⟩
      cases b
      · dsimp only [pairAt] at hnone; split_ifs at hnone with h1 h2 h3
        have hv' : HA.owner e.1 = v := hag
        have hidx_eq : (e₁ v ⟨e, hv'⟩).1 = o v := by subst hv'; omega
        exact Prod.ext (he1_symm_eq v v rfl k e hv' (by dsimp only [k]; omega)).symm rfl
      · exfalso; dsimp only [pairAt] at hnone; split_ifs at hnone with h1 h2 h3
        have hv' : HO.owner e.1 = v := hag
        subst hv'
        have := (e₂ (HO.owner e.1) ⟨e, rfl⟩).2; omega
  -- Apply the generic alternating-involution pigeonhole lemma to obtain an opaque walk `L`
  -- from an unpaired stub `s₀` at `i ∈ P` to a distinct unpaired stub `s₁` at `j ∈ P ∪ S_top`.
  obtain ⟨s₀, s₁, L, hLp, hs₀_none, hs₁_none, hiP, hj_notQ, hs₁_ne, hL0, hLend, hLnd, hLrel⟩ :=
    exists_unpaired_walk_not_in flipGood flipGood_flipGood flipGood_ne_self pairAt
      hpair_symm hpair_ne_self stubAgent P Q hunique_PQ hPQ_card
  let i := stubAgent s₀
  let j := stubAgent s₁
  have hj_PS : j ∈ P ∨ j ∈ S_top := by
    rcases hnone_mem s₁ hs₁_none with hP | hQ | hTop
    · exact Or.inl hP
    · exact absurd hQ hj_notQ
    · exact Or.inr hTop
  have hij : i ≠ j := by
    intro heq
    have hu := hunique_PQ i (Or.inl hiP)
    exact hs₁_ne (hu.unique ⟨heq.symm, hs₁_none⟩ ⟨rfl, hs₀_none⟩)
  -- Flip all heavy goods in `L` onto `HA` to obtain `C`!
  let E : Finset { g : Fin m // I.IsHeavyGood g } :=
    (Finset.range L.length).attach.image fun r =>
      (L[r.1]'(Finset.mem_range.1 r.2)).1.1
  let C : HeavyAlloc I :=
    { owner := fun g => if g ∈ E then HO.owner g else HA.owner g
      heavy_mem := fun g => by
        split_ifs
        · exact HO.heavy_mem g
        · exact HA.heavy_mem g }
  -- Check `C` agrees with `HA` outside `S`.
  have hC_out : ∀ g : { g : Fin m // I.IsHeavyGood g },
      (HA.owner g ∈ S ↔ C.owner g ∈ S) ∧ (HA.owner g ∉ S → C.owner g = HA.owner g) := by
    intro g
    by_cases hgE : g ∈ E
    · obtain ⟨r, _, hrg⟩ := Finset.mem_image.1 hgE
      have hS := hdiff_in_S (L[r.1]'(Finset.mem_range.1 r.2)).1
      rw [hrg] at hS
      refine ⟨⟨fun _ => by simp [C, hgE, hS.2], fun _ => hS.1⟩, fun hn => absurd hS.1 hn⟩
    · simp [C, hgE]
  -- Index-equality helpers for `e₁`/`e₂` (avoids `subst` on outer variables).
  have he1_idx_eq : ∀ {w₁ w₂ : Fin n} (_ : w₁ = w₂) (e : DiffGood HA HO)
      (h1 : HA.owner e.1 = w₁) (h2 : HA.owner e.1 = w₂),
      (e₁ w₁ ⟨e, h1⟩).1 = (e₁ w₂ ⟨e, h2⟩).1 := by rintro w _ rfl e h1 h2; rfl
  have he2_idx_eq : ∀ {w₁ w₂ : Fin n} (_ : w₁ = w₂) (e : DiffGood HA HO)
      (h1 : HO.owner e.1 = w₁) (h2 : HO.owner e.1 = w₂),
      (e₂ w₁ ⟨e, h1⟩).1 = (e₂ w₂ ⟨e, h2⟩).1 := by rintro w _ rfl e h1 h2; rfl
  have hRO_card : ∀ (v : Fin n) (F : Finset (Stub HA HO)),
      (∀ s ∈ F, stubAgent s = v ∧ s.2 = true ∧ ∃ t, pairAt s = some t ∧ t.2 = true) →
      F.card ≤ o v - a v - u v := by
    intro v F hF
    let φ : { s // s ∈ F } → Fin (o v) := fun s =>
      e₂ v ⟨s.1.1, by simpa [stubAgent_eq, (hF s.1 s.2).2.1] using (hF s.1 s.2).1⟩
    have hφ_inj : Function.Injective φ := fun x y hxy => by
      have hsub := congrArg Subtype.val ((e₂ v).injective hxy)
      exact Subtype.ext (Prod.ext hsub ((hF x.1 x.2).2.1.trans (hF y.1 y.2).2.1.symm))
    have hφ_ge (x : { s // s ∈ F }) : a v + u v ≤ (φ x).1 := by
      obtain ⟨hag, htb, t, hst, ht⟩ := hF x.1 x.2
      have hv' : HO.owner x.1.1.1 = v := by simpa [stubAgent_eq, htb] using hag
      have hst' : pairAt (x.1.1, true) = some t := by
        have hxe : x.1 = (x.1.1, true) := Prod.ext rfl htb
        rwa [← hxe]
      dsimp only [pairAt] at hst'
      split_ifs at hst' with h1 h2 h3
      · injection hst' with ht'; subst ht'; simp at ht
      · have hidx := he2_idx_eq hv'.symm x.1.1 hv' rfl
        have hlt2 := (e₂ (HO.owner x.1.1.1) ⟨x.1.1, rfl⟩).2
        change a v + u v ≤ (e₂ v ⟨x.1.1, hv'⟩).1
        rw [hidx, ← hv']; omega
      · have hidx := he2_idx_eq hv'.symm x.1.1 hv' rfl
        have hlt2 := (e₂ (HO.owner x.1.1.1) ⟨x.1.1, rfl⟩).2
        change a v + u v ≤ (e₂ v ⟨x.1.1, hv'⟩).1
        rw [hidx, ← hv']; omega
    let img := (Finset.univ : Finset { s // s ∈ F }).image fun x => (φ x).1
    have himg_sub : img ⊆ Finset.Ico (a v + u v) (o v) := fun idx hidx => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hidx
      exact Finset.mem_Ico.2 ⟨hφ_ge x, (φ x).2⟩
    have hle := Finset.card_le_card himg_sub
    rw [Finset.card_image_of_injective _ (fun x y h => hφ_inj (Fin.ext h)),
      Finset.card_univ, Fintype.card_coe, Nat.card_Ico] at hle
    omega
  have hRA_card : ∀ (v : Fin n) (F : Finset (Stub HA HO)),
      (∀ s ∈ F, stubAgent s = v ∧ s.2 = false ∧ ∃ t, pairAt s = some t ∧ t.2 = false) →
      F.card ≤ a v - o v - u v := by
    intro v F hF
    let φ : { s // s ∈ F } → Fin (a v) := fun s =>
      e₁ v ⟨s.1.1, by simpa [stubAgent_eq, (hF s.1 s.2).2.1] using (hF s.1 s.2).1⟩
    have hφ_inj : Function.Injective φ := fun x y hxy => by
      have hsub := congrArg Subtype.val ((e₁ v).injective hxy)
      exact Subtype.ext (Prod.ext hsub ((hF x.1 x.2).2.1.trans (hF y.1 y.2).2.1.symm))
    have hφ_ge (x : { s // s ∈ F }) : o v + u v ≤ (φ x).1 := by
      obtain ⟨hag, hfb, t, hst, ht⟩ := hF x.1 x.2
      have hv' : HA.owner x.1.1.1 = v := by simpa [stubAgent_eq, hfb] using hag
      have hst' : pairAt (x.1.1, false) = some t := by
        have hxe : x.1 = (x.1.1, false) := Prod.ext rfl hfb
        rwa [← hxe]
      dsimp only [pairAt] at hst'
      split_ifs at hst' with h1 h2 h3
      · injection hst' with ht'; subst ht'; simp at ht
      · have hidx := he1_idx_eq hv'.symm x.1.1 hv' rfl
        have hlt2 := (e₁ (HA.owner x.1.1.1) ⟨x.1.1, rfl⟩).2
        change o v + u v ≤ (e₁ v ⟨x.1.1, hv'⟩).1
        rw [hidx, ← hv']; omega
      · have hidx := he1_idx_eq hv'.symm x.1.1 hv' rfl
        have hlt2 := (e₁ (HA.owner x.1.1.1) ⟨x.1.1, rfl⟩).2
        change o v + u v ≤ (e₁ v ⟨x.1.1, hv'⟩).1
        rw [hidx, ← hv']; omega
    let img := (Finset.univ : Finset { s // s ∈ F }).image fun x => (φ x).1
    have himg_sub : img ⊆ Finset.Ico (o v + u v) (a v) := fun idx hidx => by
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hidx
      exact Finset.mem_Ico.2 ⟨hφ_ge x, (φ x).2⟩
    have hle := Finset.card_le_card himg_sub
    rw [Finset.card_image_of_injective _ (fun x y h => hφ_inj (Fin.ext h)),
      Finset.card_univ, Fintype.card_coe, Nat.card_Ico] at hle
    omega
  have hnone_maj : ∀ s : Stub HA HO, pairAt s = none →
      if s.2 then a (stubAgent s) < o (stubAgent s)
      else o (stubAgent s) < a (stubAgent s) := by
    rintro ⟨e, b⟩ hn; cases b
    · dsimp only [pairAt] at hn; split_ifs at hn with h1 h2 h3
      have := (e₁ (HA.owner e.1) ⟨e, rfl⟩).2
      simpa [stubAgent_eq] using (by omega : o (HA.owner e.1) < a (HA.owner e.1))
    · dsimp only [pairAt] at hn; split_ifs at hn with h1 h2 h3
      have := (e₂ (HO.owner e.1) ⟨e, rfl⟩).2
      simpa [stubAgent_eq] using (by omega : a (HO.owner e.1) < o (HO.owner e.1))
  have hTop_notP : ∀ v ∈ S_top, v ∉ P := fun v hT hP =>
    (Finset.mem_filter.1 hT).2.2.1 (Finset.mem_filter.1 hP).2.1
  have hTop_notQ : ∀ v ∈ S_top, v ∉ Q := fun v hT hQ => by
    rcases (Finset.mem_filter.1 hT).2.1 with h0 | hvk
    · have := (Finset.mem_filter.1 hQ).2.1; omega
    · have := (Finset.mem_filter.1 hQ).2.1; rw [hvk] at this; omega
  have hC_deg_props := stub_walk_flip_deg_bounds pairAt hpair_agent hpair_symm a o u hdiff P Q S_top
    (fun _ => rfl) (fun v hv => (hu_props v).2.2 hv) hTop_notP hTop_notQ hRO_card hRA_card hnone_maj
    hLp hs₀_none hs₁_none hiP hj_PS hij hL0 hLend hLnd hLrel E rfl C (fun _ => rfl)
  -- Verify ALL target `PermissibleHeavy` sets for `C`!
  have hiS : i ∈ S := (Finset.mem_filter.1 hiP).1
  have hi_nh : I.doubledVal A i ≠ twoX + 1 := (Finset.mem_filter.1 hiP).2.2
  have hjS : j ∈ S := by
    rcases hj_PS with hP | hTop
    · exact (Finset.mem_filter.1 hP).1
    · exact (Finset.mem_filter.1 hTop).1
  have hj_nh : I.doubledVal A j ≠ twoX + 1 := by
    rcases hj_PS with hP | hTop
    · exact (Finset.mem_filter.1 hP).2.2
    · rcases (Finset.mem_filter.1 hTop).2.1 with h0 | hjk
      · omega
      · rw [hjk]; omega
  -- Helper: any `v ∈ S` has `max (HA.hdeg v) (HO.hdeg v) * heavyDoubled ≤ twoX + 2`.
  have hmax_hd_le (v : Fin n) (hvS : v ∈ S) :
      max (HA.hdeg v) (HO.hdeg v) * I.heavyDoubled ≤ twoX + 2 := by
    have hha : HA.hdeg v = I.hdeg A v := HeavyAlloc.ofBundle_hdeg hA.1 v
    have hho : HO.hdeg v = I.hdeg O v := HeavyAlloc.ofBundle_hdeg hO.1 v
    have h1 : I.hdeg A v * I.heavyDoubled ≤ twoX + 2 := by
      have hd : I.doubledVal A v = I.heavyDoubled * I.hdeg A v + 2 * I.ldeg A v := rfl
      have hle := (hA.2.2 v hvS).2; rw [mul_comm] at hd; omega
    have h2 : I.hdeg O v * I.heavyDoubled ≤ twoX + 2 := by
      have hd : I.doubledVal O v = I.heavyDoubled * I.hdeg O v + 2 * I.ldeg O v := rfl
      have hle := (hO.2.2 v hvS).2; rw [mul_comm] at hd; omega
    rw [hha, hho]; rcases le_total (I.hdeg A v) (I.hdeg O v) with h | h
    · rw [max_eq_right h]; exact h2
    · rw [max_eq_left h]; exact h1
  have mkPerm {twoW ℓ : ℕ} (hle : ℓ * I.heavyDoubled ≤ twoW) (hpar : ℓ % 2 = twoW % 2) :
      I.PermissibleHeavy twoW ℓ := by
    have hmul_mod : (ℓ * I.heavyDoubled) % 2 = ℓ % 2 := by
      rw [Nat.mul_mod, hodd, mul_one, Nat.mod_mod]
    exact I.permissibleHeavy_iff_exists_light.2 ⟨(twoW - ℓ * I.heavyDoubled) / 2, by omega⟩
  refine ⟨C, i, j, hij, hiS, hjS, hi_nh, hj_nh, hC_out, ?_, ?_, ?_⟩
  · -- `v ∈ A_{1/2} ∪ {i, j}` → `C.hdeg v ∈ N_{1/2}`!
    intro v hvS hv
    have ⟨hparC, ⟨_, hle_max⟩, _, _⟩ := hC_deg_props v
    change C.hdeg v % 2 = (if v = i ∨ v = j then (HA.hdeg v + 1) % 2 else HA.hdeg v % 2) at hparC
    have hha : HA.hdeg v = I.hdeg A v := HeavyAlloc.ofBundle_hdeg hA.1 v
    have hmul_le : C.hdeg v * I.heavyDoubled ≤ twoX + 2 :=
      le_trans (Nat.mul_le_mul_right _ hle_max) (hmax_hd_le v hvS)
    have hpar_half : C.hdeg v % 2 = (twoX + 1) % 2 := by
      rcases hv with hA1 | rfl | rfl
      · have hvi : v ≠ i := fun h => hi_nh (h ▸ hA1)
        have hvj : v ≠ j := fun h => hj_nh (h ▸ hA1)
        simp only [hvi, hvj, or_self, ↓reduceIte] at hparC
        have := hpar_dv A v; omega
      · simp only [true_or, ↓reduceIte] at hparC
        have hAR := hA.2.2 i hiS; have := hpar_dv A i; omega
      · simp only [or_true, ↓reduceIte] at hparC
        have hAR := hA.2.2 j hjS; have := hpar_dv A j; omega
    have hmul_mod : (C.hdeg v * I.heavyDoubled) % 2 = C.hdeg v % 2 := by
      rw [Nat.mul_mod, hodd, mul_one, Nat.mod_mod]
    exact mkPerm (by omega) hpar_half
  · -- `v ∈ (A_0 ∪ {k₁}) \ {i, j}` → `C.hdeg v ∈ N_0`!
    intro v hvS hvi hvj hv0k
    have ⟨hparC, ⟨_, hle_max⟩, htop_ne, _⟩ := hC_deg_props v
    change C.hdeg v % 2 = (if v = i ∨ v = j then (HA.hdeg v + 1) % 2 else HA.hdeg v % 2) at hparC
    have hha : HA.hdeg v = I.hdeg A v := HeavyAlloc.ofBundle_hdeg hA.1 v
    have hho : HO.hdeg v = I.hdeg O v := HeavyAlloc.ofBundle_hdeg hO.1 v
    simp only [hvi, hvj, or_self, ↓reduceIte] at hparC
    have hpar0 : C.hdeg v % 2 = twoX % 2 := by
      have := hpar_dv A v
      rcases hv0k with h0 | hvk
      · omega
      · have : I.doubledVal A v = twoX + 2 := hvk ▸ hk₁_dv; omega
    have hmul_mod : (C.hdeg v * I.heavyDoubled) % 2 = C.hdeg v % 2 := by
      rw [Nat.mul_mod, hodd, mul_one, Nat.mod_mod]
    have hhd_ge1 : 1 ≤ I.heavyDoubled := I.heavyDoubled_pos
    by_cases hvTop : v ∈ S_top
    · have hle2 : C.hdeg v + 2 ≤ I.hdeg O v := by rw [← hho]; exact htop_ne hvTop hvj
      have hO_eq : I.hdeg O v * I.heavyDoubled = twoX + 2 := (Finset.mem_filter.1 hvTop).2.2.2
      have hmul : (C.hdeg v + 2) * I.heavyDoubled ≤ twoX + 2 := by
        rw [← hO_eq]; exact Nat.mul_le_mul_right _ hle2
      rw [Nat.add_mul] at hmul
      exact mkPerm (by omega) hpar0
    · have hA_le : I.hdeg A v * I.heavyDoubled ≤ twoX := by
        rcases hv0k with h0 | hvk
        · have h1 : I.doubledVal A v = I.heavyDoubled * I.hdeg A v + 2 * I.ldeg A v := rfl
          rw [mul_comm]; omega
        · rw [hvk]
          have h1 : I.doubledVal A k₁ = I.heavyDoubled * I.hdeg A k₁ + 2 * I.ldeg A k₁ := rfl
          rw [mul_comm]; omega
      have hO_le : I.hdeg O v * I.heavyDoubled ≤ twoX + 1 := by
        have hO_le2 : I.hdeg O v * I.heavyDoubled ≤ twoX + 2 := by
          have hd : I.doubledVal O v = I.heavyDoubled * I.hdeg O v + 2 * I.ldeg O v := rfl
          have hle := (hO.2.2 v hvS).2; rw [mul_comm] at hd; omega
        by_contra hgt
        have hO_eq : I.hdeg O v * I.heavyDoubled = twoX + 2 := by omega
        have hO_nh : I.doubledVal O v ≠ twoX + 1 := by
          have h1 : I.doubledVal O v = I.heavyDoubled * I.hdeg O v + 2 * I.ldeg O v := rfl
          rw [mul_comm] at h1; omega
        exact hvTop (Finset.mem_filter.2 ⟨hvS, hv0k, hO_nh, hO_eq⟩)
      have hmul_le : C.hdeg v * I.heavyDoubled ≤ twoX + 1 := by
        have h1 : max (HA.hdeg v) (HO.hdeg v) * I.heavyDoubled ≤ twoX + 1 := by
          rw [hha, hho]; rcases le_total (I.hdeg A v) (I.hdeg O v) with h | h
          · rw [max_eq_right h]; exact hO_le
          · rw [max_eq_left h]; omega
        exact le_trans (Nat.mul_le_mul_right _ hle_max) h1
      exact mkPerm (by omega) hpar0
  · -- `v ∈ A_1 \ {i, j}` → `C.hdeg v ∈ N_1`!
    intro v hvS hvi hvj hv2
    have ⟨hparC, ⟨_, hle_max⟩, _, _⟩ := hC_deg_props v
    change C.hdeg v % 2 = (if v = i ∨ v = j then (HA.hdeg v + 1) % 2 else HA.hdeg v % 2) at hparC
    have hha : HA.hdeg v = I.hdeg A v := HeavyAlloc.ofBundle_hdeg hA.1 v
    simp only [hvi, hvj, or_self, ↓reduceIte] at hparC
    have hmul_le : C.hdeg v * I.heavyDoubled ≤ twoX + 2 :=
      le_trans (Nat.mul_le_mul_right _ hle_max) (hmax_hd_le v hvS)
    have := hpar_dv A v
    exact mkPerm hmul_le (by omega)


end ParityWalkFlip

end

end Papers.arxiv_2411_06924
