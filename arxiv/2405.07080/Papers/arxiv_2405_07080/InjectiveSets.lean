module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Allen, José J. La Luz, Stephen
   Majewicz, Marcos Zyman, "Pseudocentralizers and the Chermak Delgado Measure of the Mod
   $p^{n}$ Heisenberg Group", arXiv:2405.07080, https://arxiv.org/abs/2405.07080. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_07080.Representation
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.IntervalCases


/-!
# Injective Sets, Pseudocentralizer Structure, and $\delta(H)$ in $\mathcal{H}(p^n)$

Formalization of Section 6.2 of Allen–La Luz–Majewicz–Zyman (`arXiv:2405.07080`) in Lean with
standard axioms:

- **Two-generator structure (`pseudocentralizer_quotient_two_gen`, `Theorem main1`)**:
  Universal proof that $|P(H)| = p^2 |C(H)|$ and $P(H)/C(H) \simeq (\mathbb{Z}/p\mathbb{Z})^2$
  whenever a special generating set $S$ for $H \le \mathcal{H}(p^n)$ has $|S^\dagger| \ge 2$
  (without invoking the proof-only $r_2, \widehat{r}_2$ unit claims).
- **Injective sets (`IsInjectiveCandidate`, `IsInjectiveSet`)**: existence
  (`exists_isInjectiveSet`), empty characterization (`le_center_iff_injectiveSet_eq_empty`),
  cardinality trichotomy (`injectiveSet_ncard_of_nonCentral_ncard`), repaired proper-commutativity
  lemma (`special_injectiveSet_comm_or_commutesProperly`), and the main theorem
  (`card_pseudocentralizer_of_isInjectiveSet`: $|P(H)| = p^{|I|} |C(H)|$).
- **Subgroup invariants and descent (`IsInjectiveSetForSubgroup`, `delta`)**: invariance of
  $|I|$ across special generating sets (`injectiveSet_ncard_eq`), full characterization
  $P(H) = C(H) \iff H \le Z(\mathcal{H}(p^n))$ (`pseudocentralizer_eq_centralizer_iff`), full
  quotient dichotomy (`nonempty_pseudocentralizer_quotient_centralizer_mulEquiv_of_not_le_center`),
  $|I| = 2$ for preimages $q^{-1}(H)$ (`injectiveSet_comap_heisenbergProj_ncard`), and
  $|C(H)| = p^{\delta(H)} |C(q(H))|$ (`card_centralizer_eq_pow_delta_mul`).

All declarations live inside `namespace Papers.arxiv_2405_07080`.
-/

@[expose] public section

namespace Papers.arxiv_2405_07080

open Subgroup TauCeti

section Main1

private lemma zpow_xy_eq {r : ℕ} (a : ModHeisenberg r) (k : ℤ) :
    (a ^ k).x = (k : ZMod r) * a.x ∧ (a ^ k).y = (k : ZMod r) * a.y := by
  cases k with
  | ofNat m =>
      rw [Int.ofNat_eq_natCast, zpow_natCast, pow_eq_mkVec]
      simp
  | negSucc m =>
      rw [zpow_negSucc, HeisenbergGroup.inv_x, HeisenbergGroup.inv_y, pow_eq_mkVec]
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
      constructor <;> ring

private lemma zmod_eq_mul_pow_of_dvd {p n k : ℕ} (hp : p.Prime)
    {u : ZMod (p ^ n)} (hdvd : p ^ k ∣ u.val) :
    ∃ q : ℕ, u = (q : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ k := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨q, ?_⟩
  have hu := u.natCast_zmod_val
  rw [hq, Nat.cast_mul, Nat.cast_pow, mul_comm] at hu
  exact hu.symm

private lemma zmod_mul_pow_pred_eq_mod {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (x : ZMod (p ^ n)) :
    x * (p : ZMod (p ^ n)) ^ (n - 1) =
      (((x.val % p) * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have hzero : (p : ZMod (p ^ n)) ^ n = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  calc x * (p : ZMod (p ^ n)) ^ (n - 1)
      = (x.val : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1) := by rw [x.natCast_zmod_val]
    _ = ((p * (x.val / p) + x.val % p : ℕ) : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1) := by
          rw [Nat.div_add_mod]
    _ = (x.val / p : ZMod (p ^ n)) * ((p : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (n - 1)) +
          (((x.val % p) * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := by
          push_cast; ring
    _ = (x.val / p : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ n +
          (((x.val % p) * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := by
          rw [← pow_succ', Nat.sub_add_cancel hn]
    _ = (((x.val % p) * p ^ (n - 1) : ℕ) : ZMod (p ^ n)) := by rw [hzero, mul_zero, zero_add]

private lemma pow_pred_ne_zero {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    (p : ZMod (p ^ n)) ^ (n - 1) ≠ 0 := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  intro h
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff] at h
  have hle := Nat.le_of_dvd (pow_pos hp.pos _) h
  have hlt : p ^ (n - 1) < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
  omega

private lemma pow_dvd_xy_of_closure {p n k : ℕ} (hp : p.Prime) (hkn : k ≤ n)
    {S : Set (ModHeisenberg (p ^ n))} (hS : ∀ s ∈ S, p ^ k ∣ s.x.val ∧ p ^ k ∣ s.y.val)
    {h : ModHeisenberg (p ^ n)} (hh : h ∈ Subgroup.closure S) :
    p ^ k ∣ h.x.val ∧ p ^ k ∣ h.y.val := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have hdvd_add : ∀ a b : ZMod (p ^ n), p ^ k ∣ a.val → p ^ k ∣ b.val → p ^ k ∣ (a + b).val := by
    intro a b ha hb
    rw [ZMod.val_add]
    exact (Nat.dvd_mod_iff (Nat.pow_dvd_pow p hkn)).mpr (dvd_add ha hb)
  have hdvd_neg : ∀ a : ZMod (p ^ n), p ^ k ∣ a.val → p ^ k ∣ (-a).val := by
    intro a ha
    have hadd : (a.val + (-a).val) % p ^ n = 0 := by
      rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
    have hd : p ^ k ∣ a.val + (-a).val :=
      dvd_trans (Nat.pow_dvd_pow p hkn) (Nat.dvd_of_mod_eq_zero hadd)
    exact (Nat.dvd_add_right ha).mp hd
  let K : Subgroup (ModHeisenberg (p ^ n)) :=
    { carrier := {g : ModHeisenberg (p ^ n) | p ^ k ∣ g.x.val ∧ p ^ k ∣ g.y.val}
      one_mem' := by simp [ZMod.val_zero]
      mul_mem' := fun ha hb ↦ ⟨hdvd_add _ _ ha.1 hb.1, hdvd_add _ _ ha.2 hb.2⟩
      inv_mem' := fun ha ↦ ⟨hdvd_neg _ ha.1, hdvd_neg _ ha.2⟩ }
  exact (Subgroup.closure_le K).mpr hS hh

private lemma minimize_zmodPartK_on_subgroup {p n : ℕ} (hp : p.Prime)
    {H : Subgroup (ModHeisenberg (p ^ n))} (d : ModHeisenberg (p ^ n) → ZMod (p ^ n))
    {h₂ : ModHeisenberg (p ^ n)} (hh₂ : h₂ ∈ H) (hd₂ : d h₂ ≠ 0) :
    ∃ h₀ ∈ H, ∃ k₂ : ℕ, k₂ < n ∧ d h₀ ≠ 0 ∧ zmodPartK (d h₀) = k₂ ∧
      ∀ h ∈ H, p ^ k₂ ∣ (d h).val := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ h ∈ H, d h ≠ 0 ∧ zmodPartK (d h) = k
  have hex : ∃ k, P k := ⟨zmodPartK (d h₂), h₂, hh₂, hd₂, rfl⟩
  let k₂ := Nat.find hex
  obtain ⟨h₀, hh₀, hd₀, hk₂⟩ := Nat.find_spec hex
  refine ⟨h₀, hh₀, k₂, ?_, hd₀, hk₂, fun h hh ↦ ?_⟩
  · change Nat.find hex < n; rw [← hk₂]; exact zmodPartK_lt hp hd₀
  by_cases hdh : d h = 0
  · simp [hdh, ZMod.val_zero]
  · exact pow_dvd_val_of_zmodPartK_ge hp (Nat.find_min' hex ⟨h, hh, hdh, rfl⟩)

private lemma mem_pseudocentralizer_of_forall_paperComm {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) (H : Subgroup (ModHeisenberg (p ^ n))) (z : ModHeisenberg (p ^ n))
    (hc : ∀ h ∈ H, ∃ c : ZMod (p ^ n), (paperComm h z).z = c * (p : ZMod (p ^ n)) ^ (n - 1)) :
    z ∈ Subgroup.pseudocentralizer (heisenbergProj p n) (H : Set (ModHeisenberg (p ^ n))) := by
  rw [mem_pseudocentralizer_heisenberg_iff hp]
  intro h hh
  obtain ⟨c, hch⟩ := hc h hh
  refine ⟨c.val % p, Nat.mod_lt _ hp.pos, ?_⟩
  rw [hch, zmod_mul_pow_pred_eq_mod hp hn c]

private lemma exists_two_generators_of_isSpecialGenSet {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {H : Subgroup (ModHeisenberg (p ^ n))} {S : Set (ModHeisenberg (p ^ n))}
    (hS : IsSpecialGenSet H S) {h₁ h₂ : ModHeisenberg (p ^ n)}
    (hh₁ : h₁ ∈ nonCentral S) (hnu₁ : nuElt h₁ = nuSet (nonCentral S))
    (hspec : ∀ x ∈ nonCentral S, x ≠ h₁ → ∀ w : ℕ, ¬ (x ~ₕ h₁ ^ w))
    (hh₂ : h₂ ∈ nonCentral S) (h21 : h₂ ≠ h₁) :
    ∃ z₁ z₂ : ModHeisenberg (p ^ n),
      z₁ ∈ Subgroup.pseudocentralizer (heisenbergProj p n) (H : Set (ModHeisenberg (p ^ n))) ∧
      z₂ ∈ Subgroup.pseudocentralizer (heisenbergProj p n) (H : Set (ModHeisenberg (p ^ n))) ∧
      z₁ ∉ centralizer ({h₁} : Set (ModHeisenberg (p ^ n))) ∧
      z₂ ∈ centralizer ({h₁} : Set (ModHeisenberg (p ^ n))) ∧
      z₂ ∉ centralizer (H : Set (ModHeisenberg (p ^ n))) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have hh₂H : h₂ ∈ H := hS.1 ▸ Subgroup.subset_closure hh₂.1
  let k₁ := nuElt h₁
  have hk₁_lt : k₁ < n := nuElt_lt_of_not_mem_center hp hh₁.2
  have hS_dvd : ∀ s ∈ S, p ^ k₁ ∣ s.x.val ∧ p ^ k₁ ∣ s.y.val := by
    intro s hs
    by_cases hsc : s ∈ center (ModHeisenberg (p ^ n))
    · obtain ⟨hsx, hsy⟩ := mem_center_iff.mp hsc
      simp [hsx, hsy, ZMod.val_zero]
    · have hsnc : s ∈ nonCentral S := (mem_nonCentral_iff).mpr ⟨hs, hsc⟩
      have hle : k₁ ≤ nuElt s := by change nuElt h₁ ≤ nuElt s; rw [hnu₁]; exact nuSet_le_nuElt hsnc
      exact ⟨pow_dvd_val_of_zmodPartK_ge hp (hle.trans (nuElt_le_left s)),
        pow_dvd_val_of_zmodPartK_ge hp (hle.trans (nuElt_le_right s))⟩
  have hH_dvd : ∀ h ∈ H, p ^ k₁ ∣ h.x.val ∧ p ^ k₁ ∣ h.y.val :=
    fun h hh ↦ pow_dvd_xy_of_closure hp hk₁_lt.le hS_dvd (hS.1.symm ▸ hh)
  have hnot := mem_center_iff.not.mp hh₁.2 |> not_and_or.mp
  by_cases hle : zmodPartK h₁.x ≤ zmodPartK h₁.y
  · have hk₁_eq : k₁ = zmodPartK h₁.x := by
      change nuElt h₁ = zmodPartK h₁.x; rw [nuElt_def, min_eq_left hle]
    have hx0 : h₁.x ≠ 0 := hnot.elim id fun hy hx0 ↦
      absurd ((zmodPartK_eq_n_iff hp).mpr hx0) (lt_of_le_of_lt hle (zmodPartK_lt hp hy)).ne
    let e₁x : ZMod (p ^ n) := (nuRed h₁).x
    let e₁y : ZMod (p ^ n) := (nuRed h₁).y
    have he₁x_eq : e₁x = (zmodPartR h₁.x : ZMod (p ^ n)) := by
      dsimp only [e₁x]; rw [nuRed_def, ← hk₁_eq, Nat.sub_self, pow_zero, mul_one]
    have hu_unit : IsUnit e₁x := he₁x_eq ▸ isUnit_zmodPartR hp hn hx0
    let u : ZMod (p ^ n) := e₁x⁻¹
    have heu : e₁x * u = 1 := ZMod.mul_inv_of_unit _ hu_unit
    have hue : u * e₁x = 1 := by rw [mul_comm, heu]
    have hx_eq : h₁.x = (p : ZMod (p ^ n)) ^ k₁ * e₁x := by
      rw [he₁x_eq, hk₁_eq, mul_comm]; exact zmod_factored hp h₁.x
    have hy_eq : h₁.y = (p : ZMod (p ^ n)) ^ k₁ * e₁y := by
      dsimp only [e₁y]; rw [nuRed_def]
      change h₁.y = (p : ZMod (p ^ n)) ^ k₁ *
        ((zmodPartR h₁.y : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (zmodPartK h₁.y - k₁))
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (nuElt_le_right h₁)]
      exact zmod_factored hp h₁.y
    let d : ModHeisenberg (p ^ n) → ZMod (p ^ n) := fun h ↦ h.y - h.x * u * e₁y
    have hd₁ : d h₁ = 0 := by
      dsimp only [d]; rw [hx_eq, hy_eq]
      calc (p : ZMod (p ^ n)) ^ k₁ * e₁y - (p : ZMod (p ^ n)) ^ k₁ * e₁x * u * e₁y
          = (p : ZMod (p ^ n)) ^ k₁ * e₁y - (p : ZMod (p ^ n)) ^ k₁ * (e₁x * u) * e₁y := by ring
        _ = 0 := by rw [heu, mul_one, sub_self]
    have hd₂ : d h₂ ≠ 0 := by
      intro hd0
      have hy₂ : h₂.y = h₂.x * u * e₁y := eq_of_sub_eq_zero hd0
      obtain ⟨q, hq⟩ := zmod_eq_mul_pow_of_dvd hp (hH_dvd h₂ hh₂H).1
      let w : ℕ := ((q : ZMod (p ^ n)) * u).val
      have hw : (w : ZMod (p ^ n)) = (q : ZMod (p ^ n)) * u := ZMod.natCast_zmod_val _
      have heq_xy : h₂ ~ₕ h₁ ^ w := by
        rw [equivModCenter_iff_eq_xy, pow_eq_mkVec]
        refine ⟨?_, ?_⟩
        · change h₂.x = (w : ZMod (p ^ n)) * h₁.x
          rw [hw, hx_eq]
          calc h₂.x = (q : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ k₁ * (u * e₁x) := by
                rw [hue, mul_one, hq]
            _ = (q : ZMod (p ^ n)) * u * ((p : ZMod (p ^ n)) ^ k₁ * e₁x) := by ring
        · change h₂.y = (w : ZMod (p ^ n)) * h₁.y
          rw [hw, hy_eq, hy₂, hq]; ring
      exact hspec h₂ hh₂ h21 w heq_xy
    obtain ⟨h₀, hh₀H, k₂, hk₂_lt, hd₀, hk₂, hd_dvd⟩ :=
      minimize_zmodPartK_on_subgroup hp d hh₂H hd₂
    let z₁ : ModHeisenberg (p ^ n) := mkVec 0 0 (u * (p : ZMod (p ^ n)) ^ (n - 1 - k₁))
    let z₂ : ModHeisenberg (p ^ n) := mkVec (-(p : ZMod (p ^ n)) ^ (n - 1 - k₂)) 0
      (-(u * e₁y * (p : ZMod (p ^ n)) ^ (n - 1 - k₂)))
    have hcomm_z₂ : ∀ h : ModHeisenberg (p ^ n),
        (paperComm h z₂).z = d h * (p : ZMod (p ^ n)) ^ (n - 1 - k₂) := fun h ↦ by
      rw [paperComm_eq_mkVec]
      change h.x * (-(u * e₁y * (p : ZMod (p ^ n)) ^ (n - 1 - k₂))) -
        h.y * (-(p : ZMod (p ^ n)) ^ (n - 1 - k₂)) = _
      dsimp only [d]; ring
    refine ⟨z₁, z₂, ?_, ?_, ?_, ?_, ?_⟩
    · refine mem_pseudocentralizer_of_forall_paperComm hp hn H z₁ fun h hh ↦ ?_
      obtain ⟨q, hq⟩ := zmod_eq_mul_pow_of_dvd hp (hH_dvd h hh).1
      refine ⟨(q : ZMod (p ^ n)) * u, ?_⟩
      rw [paperComm_eq_mkVec]
      change h.x * (u * (p : ZMod (p ^ n)) ^ (n - 1 - k₁)) - h.y * 0 = _
      rw [mul_zero, sub_zero, hq]
      calc (q : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ k₁ * (u * (p : ZMod (p ^ n)) ^ (n - 1 - k₁))
          = (q : ZMod (p ^ n)) * u *
              ((p : ZMod (p ^ n)) ^ k₁ * (p : ZMod (p ^ n)) ^ (n - 1 - k₁)) := by ring
        _ = (q : ZMod (p ^ n)) * u * (p : ZMod (p ^ n)) ^ (n - 1) := by
              rw [← pow_add, show k₁ + (n - 1 - k₁) = n - 1 by omega]
    · refine mem_pseudocentralizer_of_forall_paperComm hp hn H z₂ fun h hh ↦ ?_
      obtain ⟨q, hq⟩ := zmod_eq_mul_pow_of_dvd hp (hd_dvd h hh)
      refine ⟨(q : ZMod (p ^ n)), ?_⟩
      rw [hcomm_z₂ h, hq, mul_assoc, ← pow_add, show k₂ + (n - 1 - k₂) = n - 1 by omega]
    · rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec]
      change h₁.x * (u * (p : ZMod (p ^ n)) ^ (n - 1 - k₁)) - h₁.y * 0 = 0 → False
      rw [mul_zero, sub_zero, hx_eq]
      intro h0
      have h1 : (p : ZMod (p ^ n)) ^ (n - 1) = 0 := by
        calc (p : ZMod (p ^ n)) ^ (n - 1)
            = (e₁x * u) * ((p : ZMod (p ^ n)) ^ k₁ * (p : ZMod (p ^ n)) ^ (n - 1 - k₁)) := by
                rw [heu, one_mul, ← pow_add, show k₁ + (n - 1 - k₁) = n - 1 by omega]
          _ = (p : ZMod (p ^ n)) ^ k₁ * e₁x * (u * (p : ZMod (p ^ n)) ^ (n - 1 - k₁)) := by ring
          _ = 0 := h0
      exact pow_pred_ne_zero hp hn h1
    · rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, hcomm_z₂ h₁, hd₁, zero_mul]
    · intro hzC
      have h0 := (mem_centralizer_iff_comm_comp2_eq_zero (H : Set _)).mp hzC h₀ hh₀H
      rw [hcomm_z₂ h₀] at h0
      have hfac := zmod_factored hp (d h₀)
      rw [hk₂] at hfac
      conv_lhs at h0 => arg 1; rw [hfac]
      rw [mul_assoc, ← pow_add, show k₂ + (n - 1 - k₂) = n - 1 by omega] at h0
      exact pow_pred_ne_zero hp hn ((isUnit_zmodPartR hp hn hd₀).mul_right_eq_zero.mp h0)
  · have hlt : zmodPartK h₁.y < zmodPartK h₁.x := lt_of_not_ge hle
    have hk₁_eq : k₁ = zmodPartK h₁.y := by
      change nuElt h₁ = zmodPartK h₁.y; rw [nuElt_def, min_eq_right hlt.le]
    have hy0 : h₁.y ≠ 0 := fun hy0 ↦ by
      have := zmodPartK_le hp h₁.x; have := (zmodPartK_eq_n_iff hp).mpr hy0; omega
    let e₁y : ZMod (p ^ n) := (nuRed h₁).y
    let e₁x : ZMod (p ^ n) := (nuRed h₁).x
    have he₁y_eq : e₁y = (zmodPartR h₁.y : ZMod (p ^ n)) := by
      dsimp only [e₁y]; rw [nuRed_def, ← hk₁_eq, Nat.sub_self, pow_zero, mul_one]
    have hu_unit : IsUnit e₁y := he₁y_eq ▸ isUnit_zmodPartR hp hn hy0
    let u : ZMod (p ^ n) := e₁y⁻¹
    have heu : e₁y * u = 1 := ZMod.mul_inv_of_unit _ hu_unit
    have hue : u * e₁y = 1 := by rw [mul_comm, heu]
    have hy_eq : h₁.y = (p : ZMod (p ^ n)) ^ k₁ * e₁y := by
      rw [he₁y_eq, hk₁_eq, mul_comm]; exact zmod_factored hp h₁.y
    have hx_eq : h₁.x = (p : ZMod (p ^ n)) ^ k₁ * e₁x := by
      dsimp only [e₁x]; rw [nuRed_def]
      change h₁.x = (p : ZMod (p ^ n)) ^ k₁ *
        ((zmodPartR h₁.x : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ (zmodPartK h₁.x - k₁))
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le (nuElt_le_left h₁)]
      exact zmod_factored hp h₁.x
    let d : ModHeisenberg (p ^ n) → ZMod (p ^ n) := fun h ↦ h.x - h.y * u * e₁x
    have hd₁ : d h₁ = 0 := by
      dsimp only [d]; rw [hx_eq, hy_eq]
      calc (p : ZMod (p ^ n)) ^ k₁ * e₁x - (p : ZMod (p ^ n)) ^ k₁ * e₁y * u * e₁x
          = (p : ZMod (p ^ n)) ^ k₁ * e₁x - (p : ZMod (p ^ n)) ^ k₁ * (e₁y * u) * e₁x := by ring
        _ = 0 := by rw [heu, mul_one, sub_self]
    have hd₂ : d h₂ ≠ 0 := by
      intro hd0
      have hx₂ : h₂.x = h₂.y * u * e₁x := eq_of_sub_eq_zero hd0
      obtain ⟨q, hq⟩ := zmod_eq_mul_pow_of_dvd hp (hH_dvd h₂ hh₂H).2
      let w : ℕ := ((q : ZMod (p ^ n)) * u).val
      have hw : (w : ZMod (p ^ n)) = (q : ZMod (p ^ n)) * u := ZMod.natCast_zmod_val _
      have heq_xy : h₂ ~ₕ h₁ ^ w := by
        rw [equivModCenter_iff_eq_xy, pow_eq_mkVec]
        refine ⟨?_, ?_⟩
        · change h₂.x = (w : ZMod (p ^ n)) * h₁.x
          rw [hw, hx_eq, hx₂, hq]; ring
        · change h₂.y = (w : ZMod (p ^ n)) * h₁.y
          rw [hw, hy_eq]
          calc h₂.y = (q : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ k₁ * (u * e₁y) := by
                rw [hue, mul_one, hq]
            _ = (q : ZMod (p ^ n)) * u * ((p : ZMod (p ^ n)) ^ k₁ * e₁y) := by ring
      exact hspec h₂ hh₂ h21 w heq_xy
    obtain ⟨h₀, hh₀H, k₂, hk₂_lt, hd₀, hk₂, hd_dvd⟩ :=
      minimize_zmodPartK_on_subgroup hp d hh₂H hd₂
    let z₁ : ModHeisenberg (p ^ n) := mkVec (u * (p : ZMod (p ^ n)) ^ (n - 1 - k₁)) 0 0
    let z₂ : ModHeisenberg (p ^ n) := mkVec (u * e₁x * (p : ZMod (p ^ n)) ^ (n - 1 - k₂)) 0
      ((p : ZMod (p ^ n)) ^ (n - 1 - k₂))
    have hcomm_z₂ : ∀ h : ModHeisenberg (p ^ n),
        (paperComm h z₂).z = d h * (p : ZMod (p ^ n)) ^ (n - 1 - k₂) := fun h ↦ by
      rw [paperComm_eq_mkVec]
      change h.x * ((p : ZMod (p ^ n)) ^ (n - 1 - k₂)) -
        h.y * (u * e₁x * (p : ZMod (p ^ n)) ^ (n - 1 - k₂)) = _
      dsimp only [d]; ring
    refine ⟨z₁, z₂, ?_, ?_, ?_, ?_, ?_⟩
    · refine mem_pseudocentralizer_of_forall_paperComm hp hn H z₁ fun h hh ↦ ?_
      obtain ⟨q, hq⟩ := zmod_eq_mul_pow_of_dvd hp (hH_dvd h hh).2
      refine ⟨-((q : ZMod (p ^ n)) * u), ?_⟩
      rw [paperComm_eq_mkVec]
      change h.x * 0 - h.y * (u * (p : ZMod (p ^ n)) ^ (n - 1 - k₁)) = _
      rw [mul_zero, zero_sub, hq]
      calc -((q : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ k₁ *
              (u * (p : ZMod (p ^ n)) ^ (n - 1 - k₁)))
          = -((q : ZMod (p ^ n)) * u) *
              ((p : ZMod (p ^ n)) ^ k₁ * (p : ZMod (p ^ n)) ^ (n - 1 - k₁)) := by ring
        _ = -((q : ZMod (p ^ n)) * u) * (p : ZMod (p ^ n)) ^ (n - 1) := by
              rw [← pow_add, show k₁ + (n - 1 - k₁) = n - 1 by omega]
    · refine mem_pseudocentralizer_of_forall_paperComm hp hn H z₂ fun h hh ↦ ?_
      obtain ⟨q, hq⟩ := zmod_eq_mul_pow_of_dvd hp (hd_dvd h hh)
      refine ⟨(q : ZMod (p ^ n)), ?_⟩
      rw [hcomm_z₂ h, hq, mul_assoc, ← pow_add, show k₂ + (n - 1 - k₂) = n - 1 by omega]
    · rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, paperComm_eq_mkVec]
      change h₁.x * 0 - h₁.y * (u * (p : ZMod (p ^ n)) ^ (n - 1 - k₁)) = 0 → False
      rw [mul_zero, zero_sub, neg_eq_zero, hy_eq]
      intro h0
      have h1 : (p : ZMod (p ^ n)) ^ (n - 1) = 0 := by
        calc (p : ZMod (p ^ n)) ^ (n - 1)
            = (e₁y * u) * ((p : ZMod (p ^ n)) ^ k₁ * (p : ZMod (p ^ n)) ^ (n - 1 - k₁)) := by
                rw [heu, one_mul, ← pow_add, show k₁ + (n - 1 - k₁) = n - 1 by omega]
          _ = (p : ZMod (p ^ n)) ^ k₁ * e₁y * (u * (p : ZMod (p ^ n)) ^ (n - 1 - k₁)) := by ring
          _ = 0 := h0
      exact pow_pred_ne_zero hp hn h1
    · rw [mem_centralizer_singleton_iff_comm_comp2_eq_zero, hcomm_z₂ h₁, hd₁, zero_mul]
    · intro hzC
      have h0 := (mem_centralizer_iff_comm_comp2_eq_zero (H : Set _)).mp hzC h₀ hh₀H
      rw [hcomm_z₂ h₀] at h0
      have hfac := zmod_factored hp (d h₀)
      rw [hk₂] at hfac
      conv_lhs at h0 => arg 1; rw [hfac]
      rw [mul_assoc, ← pow_add, show k₂ + (n - 1 - k₂) = n - 1 by omega] at h0
      exact pow_pred_ne_zero hp hn ((isUnit_zmodPartR hp hn hd₀).mul_right_eq_zero.mp h0)

/-- Clean universal generalization of **Theorem `main1`**: whenever `S` is a special generating
set for `H ≤ ℋ(p^n)` (`n ≥ 1`) with `2 ≤ |S†|`, we have `|P(H)| = p² |C(H)|` and
`P(H) / C(H) ≃* Multiplicative (ZMod p × ZMod p)`. -/
theorem pseudocentralizer_quotient_centralizer_of_isSpecialGenSet_two_le {p n : ℕ}
    (hp : p.Prime) (hn : 1 ≤ n) {H : Subgroup (ModHeisenberg (p ^ n))}
    {S : Set (ModHeisenberg (p ^ n))} (hS : IsSpecialGenSet H S)
    (h2 : 2 ≤ (nonCentral S).ncard) :
    let P := Subgroup.pseudocentralizer (heisenbergProj p n) (H : Set (ModHeisenberg (p ^ n)))
    let C := (centralizer (H : Set (ModHeisenberg (p ^ n)))).subgroupOf P
    have : C.Normal := normal_centralizer_in_pseudocentralizer _
    Nat.card ↥P = p ^ 2 * Nat.card ↥(centralizer (H : Set (ModHeisenberg (p ^ n)))) ∧
      Nonempty ((P ⧸ C) ≃* Multiplicative (ZMod p × ZMod p)) := by
  classical
  have : NeZero p := ⟨hp.ne_zero⟩
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have : Fact p.Prime := ⟨hp⟩
  let P := Subgroup.pseudocentralizer (heisenbergProj p n) (H : Set (ModHeisenberg (p ^ n)))
  let C := (centralizer (H : Set (ModHeisenberg (p ^ n)))).subgroupOf P
  have : C.Normal := normal_centralizer_in_pseudocentralizer _
  have hne : (nonCentral S).Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  have hne_empty : nonCentral S ≠ ∅ := Set.nonempty_iff_ne_empty.mp hne
  obtain ⟨h₁, hh₁, hnu₁, hspec⟩ := hS.2.resolve_left hne_empty
  have hex_h₂ : ∃ h₂ ∈ nonCentral S, h₂ ≠ h₁ := by
    by_contra hnot; push Not at hnot
    have hsub : nonCentral S ⊆ {h₁} := fun x hx ↦ Set.mem_singleton_iff.mpr (hnot x hx)
    have hle1 : (nonCentral S).ncard ≤ 1 := by
      simpa only [Set.ncard_singleton] using Set.ncard_le_ncard hsub (Set.toFinite _)
    omega
  obtain ⟨h₂, hh₂, h21⟩ := hex_h₂
  obtain ⟨z₁, z₂, hz₁P, hz₂P, hz₁nC, hz₂C₁, hz₂nC⟩ :=
    exists_two_generators_of_isSpecialGenSet hp hn hS hh₁ hnu₁ hspec hh₂ h21
  have hh₁H : h₁ ∈ H := hS.1 ▸ Subgroup.subset_closure hh₁.1
  have hz₁nCH : z₁ ∉ centralizer (H : Set (ModHeisenberg (p ^ n))) :=
    fun h ↦ hz₁nC (centralizer_le (Set.singleton_subset_iff.mpr hh₁H) h)
  let q₁ : P ⧸ C := QuotientGroup.mk ⟨z₁, hz₁P⟩
  let q₂ : P ⧸ C := QuotientGroup.mk ⟨z₂, hz₂P⟩
  have hq₁_ne : q₁ ≠ 1 := fun h ↦
    hz₁nCH ((QuotientGroup.eq_one_iff (⟨z₁, hz₁P⟩ : P)).mp h)
  have hq₂_ne : q₂ ≠ 1 := fun h ↦
    hz₂nC ((QuotientGroup.eq_one_iff (⟨z₂, hz₂P⟩ : P)).mp h)
  obtain ⟨hcomm, hexp, hcard_cases⟩ := pseudocentralizer_quotient_centralizer_le_two_gen hp hn H
  have hno_zpow : ∀ k : ℤ, q₂ ^ k ≠ q₁ := by
    intro k hk
    have hmem : ((⟨z₂, hz₂P⟩ : P) ^ k)⁻¹ * (⟨z₁, hz₁P⟩ : P) ∈ C := by
      rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv,
        QuotientGroup.mk_zpow]
      change (q₂ ^ k)⁻¹ * q₁ = 1
      rw [hk, inv_mul_cancel]
    have hC₁ : (z₂ ^ k)⁻¹ * z₁ ∈ centralizer ({h₁} : Set (ModHeisenberg (p ^ n))) :=
      centralizer_le (Set.singleton_subset_iff.mpr hh₁H) hmem
    have hz₂k : z₂ ^ k ∈ centralizer ({h₁} : Set (ModHeisenberg (p ^ n))) :=
      (centralizer _).zpow_mem hz₂C₁ k
    have hz₁_mem : z₁ ∈ centralizer ({h₁} : Set (ModHeisenberg (p ^ n))) := by
      simpa using mul_mem hz₂k hC₁
    exact hz₁nC hz₁_mem
  have hcard_eq : Nat.card (P ⧸ C) = p ^ 2 := by
    rcases hcard_cases with h1 | hp_card | hp2_card
    · have : Subsingleton (P ⧸ C) := (Nat.card_eq_one_iff_unique.mp h1).1
      exact absurd (Subsingleton.elim q₁ 1) hq₁_ne
    · have hcyc : IsCyclic (P ⧸ C) := isCyclic_of_prime_card hp_card
      have hgen_zpow : zpowers q₂ = ⊤ := by
        have hdvd := Subgroup.card_subgroup_dvd_card (zpowers q₂)
        rw [hp_card] at hdvd
        rcases (Nat.dvd_prime hp).mp hdvd with h1 | hpeq
        · have : Subsingleton (zpowers q₂) := (Nat.card_eq_one_iff_unique.mp h1).1
          have hq2_triv : (⟨q₂, mem_zpowers q₂⟩ : zpowers q₂) = 1 := Subsingleton.elim _ _
          exact absurd (congrArg Subtype.val hq2_triv) hq₂_ne
        · exact Subgroup.eq_top_of_card_eq _ (hpeq.trans hp_card.symm)
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hgen_zpow ▸ Subgroup.mem_top q₁)
      exact absurd hk (hno_zpow k)
    · exact hp2_card
  have hP_card :
      Nat.card ↥P = p ^ 2 * Nat.card ↥(centralizer (H : Set (ModHeisenberg (p ^ n)))) := by
    have hmul := Subgroup.card_mul_index C
    have hC_card : Nat.card C = Nat.card ↥(centralizer (H : Set (ModHeisenberg (p ^ n)))) :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe
        (Subgroup.centralizer_le_pseudocentralizer _ _)).toEquiv
    rw [Subgroup.index_eq_card, hC_card, hcard_eq, mul_comm] at hmul
    exact hmul.symm
  refine ⟨hP_card, ?_⟩
  have hpow_add_mod : ∀ (u : P ⧸ C) (a b : ZMod p),
      u ^ (a + b).val = u ^ a.val * u ^ b.val := by
    intro u a b
    have hdiv := Nat.div_add_mod (a.val + b.val) p
    rw [ZMod.val_add]
    conv_rhs => rw [← pow_add, ← hdiv, pow_add, pow_mul, hexp u, one_pow, one_mul]
  let φ : Multiplicative (ZMod p × ZMod p) →* (P ⧸ C) :=
    { toFun := fun x ↦
        let ab := Multiplicative.toAdd x
        q₁ ^ ab.1.val * q₂ ^ ab.2.val
      map_one' := by simp [ZMod.val_zero]
      map_mul' := fun x y ↦ by
        let ab := Multiplicative.toAdd x
        let cd := Multiplicative.toAdd y
        change q₁ ^ (ab.1 + cd.1).val * q₂ ^ (ab.2 + cd.2).val =
          (q₁ ^ ab.1.val * q₂ ^ ab.2.val) * (q₁ ^ cd.1.val * q₂ ^ cd.2.val)
        rw [hpow_add_mod q₁ ab.1 cd.1, hpow_add_mod q₂ ab.2 cd.2]
        calc (q₁ ^ ab.1.val * q₁ ^ cd.1.val) * (q₂ ^ ab.2.val * q₂ ^ cd.2.val)
            = q₁ ^ ab.1.val * (q₁ ^ cd.1.val * q₂ ^ ab.2.val) * q₂ ^ cd.2.val := by
                simp only [mul_assoc]
          _ = q₁ ^ ab.1.val * (q₂ ^ ab.2.val * q₁ ^ cd.1.val) * q₂ ^ cd.2.val := by
                rw [hcomm (q₁ ^ cd.1.val) (q₂ ^ ab.2.val)]
          _ = (q₁ ^ ab.1.val * q₂ ^ ab.2.val) * (q₁ ^ cd.1.val * q₂ ^ cd.2.val) := by
                simp only [mul_assoc] }
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff, eq_bot_iff]
    intro x hx
    rw [MonoidHom.mem_ker] at hx
    let ab := Multiplicative.toAdd x
    have hmul1 : q₁ ^ ab.1.val * q₂ ^ ab.2.val = 1 := hx
    have ha0 : ab.1 = 0 := by
      by_contra ha
      have hq1_pow : q₁ ^ ab.1.val = q₂ ^ (-(ab.2.val : ℤ)) := by
        rw [zpow_neg, zpow_natCast]
        exact eq_inv_of_mul_eq_one_left hmul1
      let c : ZMod p := ab.1⁻¹
      have hc : c * ab.1 = 1 := by
        have hcop : Nat.Coprime ab.1.val p := (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ ha (by
          rw [← ab.1.natCast_zmod_val, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd])).symm
        have hu : IsUnit ab.1 := ⟨ZMod.unitOfCoprime ab.1.val hcop, by simp⟩
        dsimp only [c]
        rw [mul_comm]
        exact ZMod.mul_inv_of_unit ab.1 hu
      have hpow_c : (q₁ ^ ab.1.val) ^ c.val = q₁ := by
        rw [← pow_mul, mul_comm ab.1.val c.val]
        have hdiv := Nat.div_add_mod (c.val * ab.1.val) p
        have hmod : (c.val * ab.1.val) % p = 1 := by
          have := congrArg ZMod.val hc
          rw [ZMod.val_mul, ZMod.val_one] at this
          exact this
        rw [← hdiv, hmod, pow_add, pow_mul, hexp q₁, one_pow, one_mul, pow_one]
      have hcontra : q₂ ^ (-(ab.2.val : ℤ) * (c.val : ℤ)) = q₁ := by
        rw [zpow_mul, hq1_pow.symm, zpow_natCast, hpow_c]
      exact hno_zpow (-(ab.2.val : ℤ) * (c.val : ℤ)) hcontra
    have hb0 : ab.2 = 0 := by
      by_contra hb
      have hq2_pow : q₂ ^ ab.2.val = 1 := by simpa [ha0, ZMod.val_zero] using hmul1
      let c : ZMod p := ab.2⁻¹
      have hc : c * ab.2 = 1 := by
        have hcop : Nat.Coprime ab.2.val p := (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ hb (by
          rw [← ab.2.natCast_zmod_val, (ZMod.natCast_eq_zero_iff _ _).mpr hdvd])).symm
        have hu : IsUnit ab.2 := ⟨ZMod.unitOfCoprime ab.2.val hcop, by simp⟩
        dsimp only [c]
        rw [mul_comm]
        exact ZMod.mul_inv_of_unit ab.2 hu
      have hpow_c : (q₂ ^ ab.2.val) ^ c.val = q₂ := by
        rw [← pow_mul, mul_comm ab.2.val c.val]
        have hdiv := Nat.div_add_mod (c.val * ab.2.val) p
        have hmod : (c.val * ab.2.val) % p = 1 := by
          have := congrArg ZMod.val hc
          rw [ZMod.val_mul, ZMod.val_one] at this
          exact this
        rw [← hdiv, hmod, pow_add, pow_mul, hexp q₂, one_pow, one_mul, pow_one]
      rw [hq2_pow, one_pow] at hpow_c
      exact hq₂_ne hpow_c.symm
    change x = 1
    apply Multiplicative.toAdd.injective
    exact Prod.ext ha0 hb0
  have hcard_dom : Nat.card (Multiplicative (ZMod p × ZMod p)) = p ^ 2 := by
    rw [Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, sq]
  have : Fintype (P ⧸ C) := Fintype.ofFinite (P ⧸ C)
  have hbij : Function.Bijective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hcard_dom, hcard_eq]⟩
  exact ⟨(MulEquiv.ofBijective φ hbij).symm⟩

/-- **Theorem `main1`**: if `S` is a special generating set for `H ≤ ℋ(p^n)` (`n ≥ 1`) with
`S† = {h₁, h₂}` and `h₁ ≠ h₂`, then `|P(H)| = p² |C(H)|` and
`P(H) / C(H) ≃* Multiplicative (ZMod p × ZMod p)`. -/
theorem pseudocentralizer_quotient_two_gen {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {H : Subgroup (ModHeisenberg (p ^ n))} {S : Set (ModHeisenberg (p ^ n))}
    (hS : IsSpecialGenSet H S) {h₁ h₂ : ModHeisenberg (p ^ n)} (hne : h₁ ≠ h₂)
    (hpair : nonCentral S = {h₁, h₂}) :
    let P := Subgroup.pseudocentralizer (heisenbergProj p n) (H : Set (ModHeisenberg (p ^ n)))
    let C := (centralizer (H : Set (ModHeisenberg (p ^ n)))).subgroupOf P
    have : C.Normal := normal_centralizer_in_pseudocentralizer _
    Nat.card ↥P = p ^ 2 * Nat.card ↥(centralizer (H : Set (ModHeisenberg (p ^ n)))) ∧
      Nonempty ((P ⧸ C) ≃* Multiplicative (ZMod p × ZMod p)) := by
  have h2 : 2 ≤ (nonCentral S).ncard := by
    rw [hpair, Set.ncard_pair hne]
  exact pseudocentralizer_quotient_centralizer_of_isSpecialGenSet_two_le hp hn hS h2

end Main1

section InjectiveSets

/-- **Definition `d:InjectiveSet1` (candidate conditions)**: `I ⊆ S†` has size at most `2`,
satisfies `ν(I) = ν(S†) = ν(h₁)` for some `h₁ ∈ S†` when `S†` is nonempty, and when `|I| = 2`
satisfies `I = {h₁, h₂}` with `ν(h₁) = ν(S†)` and `μ(h₁, h₂) ≤ μ(h₁, hⱼ)` for all
`hⱼ ∈ S† \ {h₁}`. -/
def IsInjectiveCandidate {p n : ℕ} (S I : Set (ModHeisenberg (p ^ n))) : Prop :=
  I ⊆ nonCentral S ∧
    I.ncard ≤ 2 ∧
    ((nonCentral S).Nonempty →
      nuSet I = nuSet (nonCentral S) ∧
        ∃ h₁ ∈ nonCentral S, nuElt h₁ = nuSet (nonCentral S)) ∧
    (I.ncard = 2 →
      ∃ h₁ h₂, h₁ ≠ h₂ ∧ I = {h₁, h₂} ∧ nuElt h₁ = nuSet (nonCentral S) ∧
        ∀ hj ∈ nonCentral S, hj ≠ h₁ → muPair h₁ h₂ ≤ muPair h₁ hj)

theorem isInjectiveCandidate_def {p n : ℕ} (S I : Set (ModHeisenberg (p ^ n))) :
    IsInjectiveCandidate S I ↔
      I ⊆ nonCentral S ∧
        I.ncard ≤ 2 ∧
        ((nonCentral S).Nonempty →
          nuSet I = nuSet (nonCentral S) ∧
            ∃ h₁ ∈ nonCentral S, nuElt h₁ = nuSet (nonCentral S)) ∧
        (I.ncard = 2 →
          ∃ h₁ h₂, h₁ ≠ h₂ ∧ I = {h₁, h₂} ∧ nuElt h₁ = nuSet (nonCentral S) ∧
            ∀ hj ∈ nonCentral S, hj ≠ h₁ → muPair h₁ h₂ ≤ muPair h₁ hj) := Iff.rfl

/-- **Definition `d:InjectiveSet1`**: `I` is an **injective set** for `S` if it is a maximal-size
`IsInjectiveCandidate S I`. -/
def IsInjectiveSet {p n : ℕ} (S I : Set (ModHeisenberg (p ^ n))) : Prop :=
  IsInjectiveCandidate S I ∧
    ∀ J : Set (ModHeisenberg (p ^ n)), IsInjectiveCandidate S J → J.ncard ≤ I.ncard

theorem isInjectiveSet_def {p n : ℕ} (S I : Set (ModHeisenberg (p ^ n))) :
    IsInjectiveSet S I ↔
      IsInjectiveCandidate S I ∧
        ∀ J : Set (ModHeisenberg (p ^ n)), IsInjectiveCandidate S J → J.ncard ≤ I.ncard := Iff.rfl

private lemma exists_isInjectiveSet_of_mem {p n : ℕ} (hp : p.Prime)
    {S : Set (ModHeisenberg (p ^ n))} {h₁ : ModHeisenberg (p ^ n)} (hh₁ : h₁ ∈ nonCentral S)
    (hnu₁ : nuElt h₁ = nuSet (nonCentral S)) :
    ∃ I : Set (ModHeisenberg (p ^ n)), IsInjectiveSet S I ∧ h₁ ∈ I := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  by_cases hother : ∃ x ∈ nonCentral S, x ≠ h₁
  · let P : ℕ → Prop := fun k ↦ ∃ hj ∈ nonCentral S, hj ≠ h₁ ∧ muPair h₁ hj = k
    obtain ⟨x₀, hx₀, hx01⟩ := hother
    have hex : ∃ k, P k := ⟨muPair h₁ x₀, x₀, hx₀, hx01, rfl⟩
    obtain ⟨h₂, hh₂, h21, hk₂⟩ := Nat.find_spec hex
    let I : Set (ModHeisenberg (p ^ n)) := {h₁, h₂}
    have hI_card : I.ncard = 2 := Set.ncard_pair h21.symm
    have hI_cand : IsInjectiveCandidate S I := by
      refine ⟨Set.insert_subset hh₁ (Set.singleton_subset_iff.mpr hh₂), hI_card.le, ?_, ?_⟩
      · intro _
        refine ⟨?_, ⟨h₁, hh₁, hnu₁⟩⟩
        rw [show I = {h₁, h₂} from rfl, nuSet_pair_eq_min,
          min_eq_left (hnu₁ ▸ nuSet_le_nuElt hh₂), hnu₁]
      · intro _
        refine ⟨h₁, h₂, h21.symm, rfl, hnu₁, fun hj hhj hjne ↦ ?_⟩
        rw [hk₂]
        exact Nat.find_min' hex ⟨hj, hhj, hjne, rfl⟩
    exact ⟨I, ⟨hI_cand, fun J hJ ↦ hJ.2.1.trans_eq hI_card.symm⟩, Set.mem_insert h₁ {h₂}⟩
  · push Not at hother
    let I : Set (ModHeisenberg (p ^ n)) := {h₁}
    have hnc_eq : nonCentral S = {h₁} :=
      Set.Subset.antisymm (fun x hx ↦ Set.mem_singleton_iff.mpr (hother x hx))
        (Set.singleton_subset_iff.mpr hh₁)
    have hI_card : I.ncard = 1 := Set.ncard_singleton h₁
    have hI_cand : IsInjectiveCandidate S I := by
      refine ⟨Set.singleton_subset_iff.mpr hh₁, by omega, ?_, fun h2 ↦ by omega⟩
      intro _
      refine ⟨?_, ⟨h₁, hh₁, hnu₁⟩⟩
      rw [show I = {h₁, h₁} by simp [I], nuSet_pair_eq_min, min_self, hnu₁]
    refine ⟨I, ⟨hI_cand, fun J hJ ↦ ?_⟩, Set.mem_singleton h₁⟩
    calc J.ncard ≤ (nonCentral S).ncard := Set.ncard_le_ncard hJ.1 (Set.toFinite _)
      _ = 1 := by rw [hnc_eq, Set.ncard_singleton]
      _ = I.ncard := hI_card.symm

/-- **Lemma `l:ContainsInejectiveSet`**: every special generating set (in fact any subset) for a
subgroup of `ℋ(p^n)` (`p` prime) contains an injective set. -/
theorem exists_isInjectiveSet {p n : ℕ} (hp : p.Prime)
    (S : Set (ModHeisenberg (p ^ n))) :
    ∃ I : Set (ModHeisenberg (p ^ n)), IsInjectiveSet S I := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  by_cases hne : (nonCentral S).Nonempty
  · obtain ⟨h₁, hh₁, hnu₁⟩ := exists_mem_nuElt_eq_nuSet hne
    obtain ⟨I, hI, _⟩ := exists_isInjectiveSet_of_mem hp hh₁ hnu₁
    exact ⟨I, hI⟩
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    refine ⟨∅, ⟨⟨by simp [hne], by simp, fun h ↦ absurd h (by simp [hne]),
      fun h ↦ by simp at h⟩, fun J hJ ↦ ?_⟩⟩
    have hJ0 : J = ∅ := Set.subset_empty_iff.mp (hne ▸ hJ.1)
    simp [hJ0]

private lemma le_center_iff_nonCentral_eq_empty {r : ℕ}
    {H : Subgroup (ModHeisenberg r)} {S : Set (ModHeisenberg r)} (hgen : Subgroup.closure S = H) :
    H ≤ center (ModHeisenberg r) ↔ nonCentral S = ∅ := by
  constructor
  · intro hle
    ext x
    simp only [mem_nonCentral_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hxS hnc
    exact hnc (hle (hgen ▸ Subgroup.subset_closure hxS))
  · intro hne
    rw [← hgen, Subgroup.closure_le]
    intro x hxS
    by_contra hnc
    have hx : x ∈ nonCentral S := (mem_nonCentral_iff).mpr ⟨hxS, hnc⟩
    rw [hne] at hx
    exact hx

/-- **Lemma `emptyI`**: for any special generating set `S` of `H ≤ ℋ(p^n)` (`p` prime) and any
injective set `I` for `S`, `H ≤ Z(ℋ(p^n)) ↔ I = ∅`. -/
theorem le_center_iff_injectiveSet_eq_empty {p n : ℕ} (hp : p.Prime)
    {H : Subgroup (ModHeisenberg (p ^ n))} {S I : Set (ModHeisenberg (p ^ n))}
    (hS : IsSpecialGenSet H S) (hI : IsInjectiveSet S I) :
    H ≤ center (ModHeisenberg (p ^ n)) ↔ I = ∅ := by
  constructor
  · intro hle
    have hnc0 : nonCentral S = ∅ := (le_center_iff_nonCentral_eq_empty hS.1).mp hle
    exact Set.subset_empty_iff.mp (hnc0 ▸ hI.1.1)
  · intro hI0
    by_contra hnot
    have hne : (nonCentral S).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h0
      exact hnot ((le_center_iff_nonCentral_eq_empty hS.1).mpr h0)
    have hnu_eq : nuSet I = nuSet (nonCentral S) := (hI.1.2.2.1 hne).1
    rw [hI0, nuSet_empty] at hnu_eq
    have hlt : nuSet (nonCentral S) < n :=
      nuSet_lt_of_subset_nonCentral hp hne fun x hx ↦ (mem_nonCentral_iff).mpr ⟨trivial, hx.2⟩
    omega

/-- **Lemma `Isize` (cardinality 0 iff)**: `|S†| = 0 ↔ |I| = 0`. -/
theorem injectiveSet_ncard_eq_zero_iff {p n : ℕ} (hp : p.Prime)
    {H : Subgroup (ModHeisenberg (p ^ n))} {S I : Set (ModHeisenberg (p ^ n))}
    (hS : IsSpecialGenSet H S) (hI : IsInjectiveSet S I) :
    (nonCentral S).ncard = 0 ↔ I.ncard = 0 := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have hfinS : (nonCentral S).Finite := Set.toFinite _
  have hfinI : I.Finite := Set.toFinite _
  rw [Set.ncard_eq_zero hfinS, Set.ncard_eq_zero hfinI,
    ← le_center_iff_nonCentral_eq_empty hS.1, le_center_iff_injectiveSet_eq_empty hp hS hI]

/-- **Lemma `Isize` (cardinality 1 iff)**: `|S†| = 1 ↔ |I| = 1`. -/
theorem injectiveSet_ncard_eq_one_iff {p n : ℕ} (hp : p.Prime)
    {H : Subgroup (ModHeisenberg (p ^ n))} {S I : Set (ModHeisenberg (p ^ n))}
    (hS : IsSpecialGenSet H S) (hI : IsInjectiveSet S I) :
    (nonCentral S).ncard = 1 ↔ I.ncard = 1 := by
  classical
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  constructor
  · intro h1
    have hI0 : I.ncard ≠ 0 := fun h ↦ by
      have hS0 := (injectiveSet_ncard_eq_zero_iff hp hS hI).mpr h
      omega
    have hle1 : I.ncard ≤ 1 := h1 ▸ Set.ncard_le_ncard hI.1.1 (Set.toFinite _)
    omega
  · intro h1
    have hne : (nonCentral S).Nonempty := by
      by_contra h0
      rw [Set.not_nonempty_iff_eq_empty] at h0
      have hI0 := (injectiveSet_ncard_eq_zero_iff hp hS hI).mp (by simp [h0])
      omega
    have hpos : 0 < (nonCentral S).ncard := (Set.ncard_pos (Set.toFinite _)).mpr hne
    by_contra hne1
    have h2 : 2 ≤ (nonCentral S).ncard := by omega
    obtain ⟨h₁, hh₁, hnu₁⟩ := exists_mem_nuElt_eq_nuSet hne
    have hother : ∃ x ∈ nonCentral S, x ≠ h₁ := by
      by_contra hnot; push Not at hnot
      have hsub : nonCentral S ⊆ {h₁} := fun x hx ↦ Set.mem_singleton_iff.mpr (hnot x hx)
      have hle : (nonCentral S).ncard ≤ 1 := by
        simpa only [Set.ncard_singleton] using Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
    obtain ⟨x₀, hx₀, hx01⟩ := hother
    let Pnat : ℕ → Prop := fun k ↦ ∃ hj ∈ nonCentral S, hj ≠ h₁ ∧ muPair h₁ hj = k
    have hex : ∃ k, Pnat k := ⟨muPair h₁ x₀, x₀, hx₀, hx01, rfl⟩
    obtain ⟨h₂, hh₂, h21, hk₂⟩ := Nat.find_spec hex
    let J' : Set (ModHeisenberg (p ^ n)) := {h₁, h₂}
    have hJ'_card : J'.ncard = 2 := Set.ncard_pair h21.symm
    have hJ'_cand : IsInjectiveCandidate S J' := by
      refine ⟨Set.insert_subset hh₁ (Set.singleton_subset_iff.mpr hh₂), hJ'_card.le, ?_, ?_⟩
      · intro _
        refine ⟨?_, ⟨h₁, hh₁, hnu₁⟩⟩
        rw [show J' = {h₁, h₂} from rfl, nuSet_pair_eq_min,
          min_eq_left (hnu₁ ▸ nuSet_le_nuElt hh₂), hnu₁]
      · intro _
        refine ⟨h₁, h₂, h21.symm, rfl, hnu₁, fun hj hhj hjne ↦ ?_⟩
        rw [hk₂]
        exact Nat.find_min' hex ⟨hj, hhj, hjne, rfl⟩
    have h2le := hI.2 J' hJ'_cand
    omega

/-- **Lemma `Isize` (cardinality 2 iff)**: `2 ≤ |S†| ↔ |I| = 2`. -/
theorem injectiveSet_ncard_eq_two_iff {p n : ℕ} (hp : p.Prime)
    {H : Subgroup (ModHeisenberg (p ^ n))} {S I : Set (ModHeisenberg (p ^ n))}
    (hS : IsSpecialGenSet H S) (hI : IsInjectiveSet S I) :
    2 ≤ (nonCentral S).ncard ↔ I.ncard = 2 := by
  have hle2 : I.ncard ≤ 2 := hI.1.2.1
  have h0 := injectiveSet_ncard_eq_zero_iff hp hS hI
  have h1 := injectiveSet_ncard_eq_one_iff hp hS hI
  omega

/-- **Lemma `Isize`**: for any special generating set `S` of `H ≤ ℋ(p^n)` (`p` prime) and
injective set `I` for `S`, `|I|` equals `0`, `1`, or `2` according as `|S†| = 0`, `|S†| = 1`, or
`|S†| ≥ 2`. -/
theorem injectiveSet_ncard_of_nonCentral_ncard {p n : ℕ} (hp : p.Prime)
    {H : Subgroup (ModHeisenberg (p ^ n))} {S I : Set (ModHeisenberg (p ^ n))}
    (hS : IsSpecialGenSet H S) (hI : IsInjectiveSet S I) :
    ((nonCentral S).ncard = 0 → I.ncard = 0) ∧
      ((nonCentral S).ncard = 1 → I.ncard = 1) ∧
      (2 ≤ (nonCentral S).ncard → I.ncard = 2) :=
  ⟨(injectiveSet_ncard_eq_zero_iff hp hS hI).mp,
    (injectiveSet_ncard_eq_one_iff hp hS hI).mp,
    (injectiveSet_ncard_eq_two_iff hp hS hI).mp⟩

/-- **Lemma `l:Special` (repaired)**: when `S` is a special generating set for `H` at `h₁` in
which every commuting element of `S† \ {h₁}` is supercommuting with `h₁`, every
`hⱼ ∈ S† \ {h₁}` either fails to commute with `h₁` or commutes properly with `h₁`. -/
theorem special_injectiveSet_comm_or_commutesProperly {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {H : Subgroup (ModHeisenberg (p ^ n))} {S : Set (ModHeisenberg (p ^ n))}
    {h₁ : ModHeisenberg (p ^ n)} (hS : IsSpecialGenSetAt H S h₁)
    (hsup : ∀ x ∈ nonCentral S, x ≠ h₁ → Commute x h₁ → IsSupercommuting h₁ x) :
    ∀ hj ∈ nonCentral S, hj ≠ h₁ → ¬ Commute h₁ hj ∨ CommutesProperly h₁ hj := by
  intro hj hhj hjne
  by_cases hcomm : Commute h₁ hj
  · exact Or.inr (commutesProperly_of_isSpecialGenSetAt hp hn hS hhj hjne
      (hsup hj hhj hjne hcomm.symm))
  · exact Or.inl hcomm

/-- **Lemma `l:Special` (existence form via Lemma `super`)**: whenever `H ≰ Z(ℋ(p^n))`, there
exist a special generating set `T` for `H` at `h₁` and an injective set `I` for `T` with
`h₁ ∈ I` such that every `hⱼ ∈ T† \ {h₁}` either does not commute with `h₁` or commutes properly
with `h₁`. -/
theorem exists_special_injectiveSet_comm_or_commutesProperly {p n : ℕ} (hp : p.Prime)
    (hn : 1 ≤ n) {H : Subgroup (ModHeisenberg (p ^ n))}
    (hne : ¬ H ≤ center (ModHeisenberg (p ^ n))) :
    ∃ T I : Set (ModHeisenberg (p ^ n)), ∃ h₁ : ModHeisenberg (p ^ n),
      IsSpecialGenSetAt H T h₁ ∧ IsInjectiveSet T I ∧ h₁ ∈ I ∧
        ∀ hj ∈ nonCentral T, hj ≠ h₁ → ¬ Commute h₁ hj ∨ CommutesProperly h₁ hj := by
  obtain ⟨S, hS⟩ := exists_specialGenSet hp H
  have hSne : (nonCentral S).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro h0
    exact hne ((le_center_iff_nonCentral_eq_empty hS.1).mpr h0)
  obtain ⟨h₁, hh₁, hnu₁⟩ := exists_mem_nuElt_eq_nuSet hSne
  obtain ⟨T, hT, hh₁T, hnuT, hspecT, hsupT⟩ := super_two hp hn hS hh₁ hnu₁
  have hT_at : IsSpecialGenSetAt H T h₁ := ⟨hT.1, hh₁T, hnuT, hspecT⟩
  obtain ⟨I, hI, hh₁I⟩ := exists_isInjectiveSet_of_mem hp hh₁T hnuT
  exact ⟨T, I, h₁, hT_at, hI, hh₁I,
    special_injectiveSet_comm_or_commutesProperly hp hn hT_at hsupT⟩

/-- **Theorem `main` (case `|I| = 0`)**: `P(H) = C(H)` and `|P(H)| = |C(H)|`. -/
theorem card_pseudocentralizer_of_isInjectiveSet_zero {p n : ℕ} (hp : p.Prime)
    {H : Subgroup (ModHeisenberg (p ^ n))} {S I : Set (ModHeisenberg (p ^ n))}
    (hS : IsSpecialGenSet H S) (hI : IsInjectiveSet S I) (h0 : I.ncard = 0) :
    Subgroup.pseudocentralizer (heisenbergProj p n) (H : Set (ModHeisenberg (p ^ n))) =
      centralizer (H : Set (ModHeisenberg (p ^ n))) ∧
      Nat.card ↥(Subgroup.pseudocentralizer (heisenbergProj p n)
        (H : Set (ModHeisenberg (p ^ n)))) =
      Nat.card ↥(centralizer (H : Set (ModHeisenberg (p ^ n)))) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have hI0 : I = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp h0
  have hZ : H ≤ center (ModHeisenberg (p ^ n)) :=
    (le_center_iff_injectiveSet_eq_empty hp hS hI).mpr hI0
  have hC : centralizer (H : Set (ModHeisenberg (p ^ n))) = ⊤ :=
    centralizer_eq_top_iff_subset.mpr hZ
  have hPC : Subgroup.pseudocentralizer (heisenbergProj p n)
      (H : Set (ModHeisenberg (p ^ n))) = centralizer (H : Set (ModHeisenberg (p ^ n))) :=
    le_antisymm (hC ▸ le_top) (Subgroup.centralizer_le_pseudocentralizer _ _)
  exact ⟨hPC, congrArg (fun K : Subgroup (ModHeisenberg (p ^ n)) ↦ Nat.card ↥K) hPC⟩

private noncomputable def quotientMulEquivOfEq {G : Type*} [Group G]
    {A B C D : Subgroup G} (hAB : A = B) (hCD : C = D)
    [(C.subgroupOf A).Normal] [(D.subgroupOf B).Normal] :
    (A ⧸ C.subgroupOf A) ≃* (B ⧸ D.subgroupOf B) :=
  let f : (A ⧸ C.subgroupOf A) →* (B ⧸ D.subgroupOf B) := QuotientGroup.lift (C.subgroupOf A)
    ((QuotientGroup.mk' (D.subgroupOf B)).comp (MulEquiv.subgroupCongr hAB).toMonoidHom)
    fun x hx ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      change x.1 ∈ D
      rw [← hCD]; exact hx
  let g : (B ⧸ D.subgroupOf B) →* (A ⧸ C.subgroupOf A) := QuotientGroup.lift (D.subgroupOf B)
    ((QuotientGroup.mk' (C.subgroupOf A)).comp (MulEquiv.subgroupCongr hAB.symm).toMonoidHom)
    fun x hx ↦ by
      rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff]
      change x.1 ∈ C
      rw [hCD]; exact hx
  { toFun := f
    invFun := g
    map_mul' := map_mul f
    left_inv := fun q ↦ by obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; rfl
    right_inv := fun q ↦ by obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q; rfl }

/-- **Theorem `main` (case `|I| = 1`)**: `|P(H)| = p |C(H)|` and
`P(H) / C(H) ≃* Multiplicative (ZMod p)`. -/
theorem card_pseudocentralizer_of_isInjectiveSet_one {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {H : Subgroup (ModHeisenberg (p ^ n))} {S I : Set (ModHeisenberg (p ^ n))}
    (hS : IsSpecialGenSet H S) (hI : IsInjectiveSet S I) (h1 : I.ncard = 1) :
    let P := Subgroup.pseudocentralizer (heisenbergProj p n) (H : Set (ModHeisenberg (p ^ n)))
    let C := (centralizer (H : Set (ModHeisenberg (p ^ n)))).subgroupOf P
    have : C.Normal := normal_centralizer_in_pseudocentralizer _
    Nat.card ↥P = p * Nat.card ↥(centralizer (H : Set (ModHeisenberg (p ^ n)))) ∧
      Nonempty ((P ⧸ C) ≃* Multiplicative (ZMod p)) := by
  let P := Subgroup.pseudocentralizer (heisenbergProj p n) (H : Set (ModHeisenberg (p ^ n)))
  let C := (centralizer (H : Set (ModHeisenberg (p ^ n)))).subgroupOf P
  have : C.Normal := normal_centralizer_in_pseudocentralizer _
  have hS1 : (nonCentral S).ncard = 1 := (injectiveSet_ncard_eq_one_iff hp hS hI).mpr h1
  obtain ⟨h₁, hSing⟩ := Set.ncard_eq_one.mp hS1
  have h₁_nc : h₁ ∉ center (ModHeisenberg (p ^ n)) := by
    have hmem : h₁ ∈ nonCentral S := hSing ▸ Set.mem_singleton h₁
    exact hmem.2
  have hP_eq :
      P = Subgroup.pseudocentralizer (heisenbergProj p n) ({h₁} : Set (ModHeisenberg (p ^ n))) := by
    dsimp only [P]
    rw [← hS.1, pseudocentralizer_closure_eq_nonCentral, hSing]
  have hC_eq :
      centralizer (H : Set (ModHeisenberg (p ^ n))) =
        centralizer ({h₁} : Set (ModHeisenberg (p ^ n))) := by
    rw [← hS.1, centralizer_closure_eq_nonCentral, hSing]
  refine ⟨?_, ?_⟩
  · change Nat.card ↥P = _
    rw [hP_eq, hC_eq]
    exact card_pseudocentralizer_singleton_of_not_mem_center hp hn h₁_nc
  · have : ((centralizer ({h₁} : Set (ModHeisenberg (p ^ n)))).subgroupOf
        (Subgroup.pseudocentralizer (heisenbergProj p n)
          ({h₁} : Set (ModHeisenberg (p ^ n))))).Normal :=
      normal_centralizer_in_pseudocentralizer _
    exact ⟨(quotientMulEquivOfEq hP_eq hC_eq).trans
      (pseudocentralizerQuotientCentralizerMulEquiv hp hn h₁_nc)⟩

/-- **Theorem `main` (case `|I| = 2`)**: `|P(H)| = p² |C(H)|` and
`P(H) / C(H) ≃* Multiplicative (ZMod p × ZMod p)`. -/
theorem card_pseudocentralizer_of_isInjectiveSet_two {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {H : Subgroup (ModHeisenberg (p ^ n))} {S I : Set (ModHeisenberg (p ^ n))}
    (hS : IsSpecialGenSet H S) (hI : IsInjectiveSet S I) (h2 : I.ncard = 2) :
    let P := Subgroup.pseudocentralizer (heisenbergProj p n) (H : Set (ModHeisenberg (p ^ n)))
    let C := (centralizer (H : Set (ModHeisenberg (p ^ n)))).subgroupOf P
    have : C.Normal := normal_centralizer_in_pseudocentralizer _
    Nat.card ↥P = p ^ 2 * Nat.card ↥(centralizer (H : Set (ModHeisenberg (p ^ n)))) ∧
      Nonempty ((P ⧸ C) ≃* Multiplicative (ZMod p × ZMod p)) :=
  pseudocentralizer_quotient_centralizer_of_isSpecialGenSet_two_le hp hn hS
    ((injectiveSet_ncard_eq_two_iff hp hS hI).mpr h2)

/-- **Theorem `main` (unified and three-case form)**: if `S` is a special generating set for
`H ≤ ℋ(p^n)` (`n ≥ 1`) and `I` is an injective set for `S`, then `|P(H)| = p^{|I|} |C(H)|` and
each of the three cardinality cases (`|I| = 0, 1, 2`) holds. -/
theorem card_pseudocentralizer_of_isInjectiveSet {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {H : Subgroup (ModHeisenberg (p ^ n))} {S I : Set (ModHeisenberg (p ^ n))}
    (hS : IsSpecialGenSet H S) (hI : IsInjectiveSet S I) :
    Nat.card ↥(Subgroup.pseudocentralizer (heisenbergProj p n)
        (H : Set (ModHeisenberg (p ^ n)))) =
        p ^ I.ncard * Nat.card ↥(centralizer (H : Set (ModHeisenberg (p ^ n)))) ∧
      (I.ncard = 0 →
        Nat.card ↥(Subgroup.pseudocentralizer (heisenbergProj p n)
          (H : Set (ModHeisenberg (p ^ n)))) =
        Nat.card ↥(centralizer (H : Set (ModHeisenberg (p ^ n))))) ∧
      (I.ncard = 1 →
        Nat.card ↥(Subgroup.pseudocentralizer (heisenbergProj p n)
          (H : Set (ModHeisenberg (p ^ n)))) =
        p * Nat.card ↥(centralizer (H : Set (ModHeisenberg (p ^ n))))) ∧
      (I.ncard = 2 →
        Nat.card ↥(Subgroup.pseudocentralizer (heisenbergProj p n)
          (H : Set (ModHeisenberg (p ^ n)))) =
        p ^ 2 * Nat.card ↥(centralizer (H : Set (ModHeisenberg (p ^ n))))) := by
  have hle2 : I.ncard ≤ 2 := hI.1.2.1
  refine ⟨?_,
    fun h0 ↦ (card_pseudocentralizer_of_isInjectiveSet_zero hp hS hI h0).2,
    fun h1 ↦ (card_pseudocentralizer_of_isInjectiveSet_one hp hn hS hI h1).1,
    fun h2 ↦ (card_pseudocentralizer_of_isInjectiveSet_two hp hn hS hI h2).1⟩
  interval_cases hc : I.ncard
  · rw [pow_zero, one_mul]
    exact (card_pseudocentralizer_of_isInjectiveSet_zero hp hS hI hc).2
  · rw [pow_one]
    exact (card_pseudocentralizer_of_isInjectiveSet_one hp hn hS hI hc).1
  · exact (card_pseudocentralizer_of_isInjectiveSet_two hp hn hS hI hc).1

end InjectiveSets

section SubgroupInjectiveSetsAndDelta

/-- **Definition `d:InjectiveSetForSubgroup`**: `I` is an **injective set for a subgroup**
`H ≤ ℋ(p^n)` if it is an injective set for some special generating set `S` for `H`. -/
def IsInjectiveSetForSubgroup {p n : ℕ} (H : Subgroup (ModHeisenberg (p ^ n)))
    (I : Set (ModHeisenberg (p ^ n))) : Prop :=
  ∃ S : Set (ModHeisenberg (p ^ n)), IsSpecialGenSet H S ∧ IsInjectiveSet S I

theorem isInjectiveSetForSubgroup_def {p n : ℕ} (H : Subgroup (ModHeisenberg (p ^ n)))
    (I : Set (ModHeisenberg (p ^ n))) :
    IsInjectiveSetForSubgroup H I ↔
      ∃ S : Set (ModHeisenberg (p ^ n)), IsSpecialGenSet H S ∧ IsInjectiveSet S I := Iff.rfl

theorem exists_isInjectiveSetForSubgroup {p n : ℕ} (hp : p.Prime)
    (H : Subgroup (ModHeisenberg (p ^ n))) :
    ∃ I : Set (ModHeisenberg (p ^ n)), IsInjectiveSetForSubgroup H I := by
  obtain ⟨S, hS⟩ := exists_specialGenSet hp H
  obtain ⟨I, hI⟩ := exists_isInjectiveSet hp S
  exact ⟨I, S, hS, hI⟩

/-- **Corollary `c:InjectiveForSubgroup`**: if `I₁, I₂` are injective sets for special generating
sets `S₁, S₂` of the same subgroup `H ≤ ℋ(p^n)` (`n ≥ 1`), then `|I₁| = |I₂|`. -/
theorem injectiveSet_ncard_eq {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {H : Subgroup (ModHeisenberg (p ^ n))} {S₁ S₂ I₁ I₂ : Set (ModHeisenberg (p ^ n))}
    (hS₁ : IsSpecialGenSet H S₁) (hI₁ : IsInjectiveSet S₁ I₁)
    (hS₂ : IsSpecialGenSet H S₂) (hI₂ : IsInjectiveSet S₂ I₂) :
    I₁.ncard = I₂.ncard := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  have h1 := (card_pseudocentralizer_of_isInjectiveSet hp hn hS₁ hI₁).1
  have h2 := (card_pseudocentralizer_of_isInjectiveSet hp hn hS₂ hI₂).1
  have hpow : p ^ I₁.ncard = p ^ I₂.ncard :=
    Nat.eq_of_mul_eq_mul_right Nat.card_pos (h1.symm.trans h2)
  exact Nat.pow_right_injective hp.two_le hpow

theorem IsInjectiveSetForSubgroup.ncard_eq {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {H : Subgroup (ModHeisenberg (p ^ n))} {I₁ I₂ : Set (ModHeisenberg (p ^ n))}
    (hI₁ : IsInjectiveSetForSubgroup H I₁) (hI₂ : IsInjectiveSetForSubgroup H I₂) :
    I₁.ncard = I₂.ncard := by
  obtain ⟨S₁, hS₁, hSI₁⟩ := hI₁
  obtain ⟨S₂, hS₂, hSI₂⟩ := hI₂
  exact injectiveSet_ncard_eq hp hn hS₁ hSI₁ hS₂ hSI₂

/-- **Lemma `PnoC2` (full equivalence)**: for any `H ≤ ℋ(p^n)` (`n ≥ 1`),
`P(H) = C(H) ↔ H ≤ Z(ℋ(p^n))`. -/
theorem pseudocentralizer_eq_centralizer_iff {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (H : Subgroup (ModHeisenberg (p ^ n))) :
    Subgroup.pseudocentralizer (heisenbergProj p n) (H : Set (ModHeisenberg (p ^ n))) =
      centralizer (H : Set (ModHeisenberg (p ^ n))) ↔
      H ≤ center (ModHeisenberg (p ^ n)) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  constructor
  · intro heq
    obtain ⟨S, hS⟩ := exists_specialGenSet hp H
    obtain ⟨I, hI⟩ := exists_isInjectiveSet hp S
    have hcard := (card_pseudocentralizer_of_isInjectiveSet hp hn hS hI).1
    rw [heq] at hcard
    have hpow : 1 = p ^ I.ncard :=
      Nat.eq_of_mul_eq_mul_right Nat.card_pos (by simpa using hcard)
    have hI_card : I.ncard = 0 := by
      have hpow' : p ^ 0 = p ^ I.ncard := by simpa using hpow
      exact (Nat.pow_right_injective hp.two_le hpow').symm
    have hI0 : I = ∅ := (Set.ncard_eq_zero (Set.toFinite _)).mp hI_card
    exact (le_center_iff_injectiveSet_eq_empty hp hS hI).mpr hI0
  · intro hZ
    have hC : centralizer (H : Set (ModHeisenberg (p ^ n))) = ⊤ :=
      centralizer_eq_top_iff_subset.mpr hZ
    exact le_antisymm (hC ▸ le_top) (Subgroup.centralizer_le_pseudocentralizer _ _)

/-- **Lemma `diagramChasing` (full quotient isomorphism dichotomy)**: whenever `H ≤ ℋ(p^n)`
(`n ≥ 1`) is not contained in `Z(ℋ(p^n))`, `P(H) / C(H)` is isomorphic to either
`Multiplicative (ZMod p)` or `Multiplicative (ZMod p × ZMod p)`. -/
theorem nonempty_pseudocentralizer_quotient_centralizer_mulEquiv_of_not_le_center {p n : ℕ}
    (hp : p.Prime) (hn : 1 ≤ n) {H : Subgroup (ModHeisenberg (p ^ n))}
    (hne : ¬ H ≤ center (ModHeisenberg (p ^ n))) :
    let P := Subgroup.pseudocentralizer (heisenbergProj p n) (H : Set (ModHeisenberg (p ^ n)))
    let C := (centralizer (H : Set (ModHeisenberg (p ^ n)))).subgroupOf P
    have : C.Normal := normal_centralizer_in_pseudocentralizer _
    Nonempty ((P ⧸ C) ≃* Multiplicative (ZMod p)) ∨
      Nonempty ((P ⧸ C) ≃* Multiplicative (ZMod p × ZMod p)) := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  obtain ⟨S, hS⟩ := exists_specialGenSet hp H
  obtain ⟨I, hI⟩ := exists_isInjectiveSet hp S
  have hI_ne : I ≠ ∅ := fun h0 ↦ hne ((le_center_iff_injectiveSet_eq_empty hp hS hI).mpr h0)
  have hI_pos : 0 < I.ncard := (Set.ncard_pos (Set.toFinite _)).mpr
    (Set.nonempty_iff_ne_empty.mpr hI_ne)
  have hle2 : I.ncard ≤ 2 := hI.1.2.1
  rcases (show I.ncard = 1 ∨ I.ncard = 2 by omega) with h1 | h2
  · exact Or.inl (card_pseudocentralizer_of_isInjectiveSet_one hp hn hS hI h1).2
  · exact Or.inr (card_pseudocentralizer_of_isInjectiveSet_two hp hn hS hI h2).2

private lemma zmod_factor_dvd_of_zmodPartK_le {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {u v : ZMod (p ^ n)} (hu : u ≠ 0) (hle : zmodPartK u ≤ zmodPartK v) :
    ∃ c : ZMod (p ^ n), v = c * u := by
  let c : ZMod (p ^ n) :=
    (zmodPartR v : ZMod (p ^ n)) * (zmodPartR u : ZMod (p ^ n))⁻¹ *
      (p : ZMod (p ^ n)) ^ (zmodPartK v - zmodPartK u)
  refine ⟨c, ?_⟩
  have hinv : (zmodPartR u : ZMod (p ^ n))⁻¹ * (zmodPartR u : ZMod (p ^ n)) = 1 := by
    rw [mul_comm]; exact ZMod.mul_inv_of_unit _ (isUnit_zmodPartR hp hn hu)
  conv_lhs => rw [zmod_factored hp v]
  conv_rhs => rhs; rw [zmod_factored hp u]
  dsimp only [c]
  calc (zmodPartR v : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ zmodPartK v
      = (zmodPartR v : ZMod (p ^ n)) * 1 *
          ((p : ZMod (p ^ n)) ^ (zmodPartK v - zmodPartK u) *
            (p : ZMod (p ^ n)) ^ zmodPartK u) := by
          rw [mul_one, ← pow_add, Nat.sub_add_cancel hle]
    _ = (zmodPartR v : ZMod (p ^ n)) * (zmodPartR u : ZMod (p ^ n))⁻¹ *
          (p : ZMod (p ^ n)) ^ (zmodPartK v - zmodPartK u) *
          ((zmodPartR u : ZMod (p ^ n)) * (p : ZMod (p ^ n)) ^ zmodPartK u) := by
          rw [← hinv]; ring

/-- **Lemma `inj-size`**: for any prime `p`, `n ≥ 1`, and subgroup `H ≤ ℋ(p^{n-1})`, every
injective set `I` for `q⁻¹(H)` has cardinality `2`. -/
theorem injectiveSet_comap_heisenbergProj_ncard {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (H : Subgroup (ModHeisenberg (p ^ (n - 1)))) {I : Set (ModHeisenberg (p ^ n))}
    (hI : IsInjectiveSetForSubgroup (H.comap (heisenbergProj p n)) I) :
    I.ncard = 2 := by
  have : NeZero (p ^ n) := ⟨(pow_pos hp.pos n).ne'⟩
  let K := H.comap (heisenbergProj p n)
  obtain ⟨S, hS, hSI⟩ := hI
  let g₁ : ModHeisenberg (p ^ n) := mkVec ((p : ZMod (p ^ n)) ^ (n - 1)) 0 0
  let g₂ : ModHeisenberg (p ^ n) := mkVec 0 0 ((p : ZMod (p ^ n)) ^ (n - 1))
  have hg_ker : ∀ g : ModHeisenberg (p ^ n),
      (g.x = 0 ∨ g.x = (p : ZMod (p ^ n)) ^ (n - 1)) →
      (g.y = 0 ∨ g.y = (p : ZMod (p ^ n)) ^ (n - 1)) → g.z = 0 →
      g ∈ (heisenbergProj p n).ker := by
    intro g hgx hgy hgz
    rw [mem_ker_heisenbergProj_iff hp]
    have hdvd : ∀ u : ZMod (p ^ n), u = 0 ∨ u = (p : ZMod (p ^ n)) ^ (n - 1) →
        p ^ (n - 1) ∣ u.val := fun u hu ↦ by
      rcases hu with rfl | rfl
      · simp [ZMod.val_zero]
      · have hlt : p ^ (n - 1) < p ^ n := Nat.pow_lt_pow_right hp.one_lt (by omega)
        rw [← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
    exact ⟨hdvd g.x hgx, hdvd g.y hgy, by simp [hgz, ZMod.val_zero]⟩
  have hg₁K : g₁ ∈ K := by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp (hg_ker g₁ (Or.inr rfl) (Or.inl rfl) rfl)]
    exact H.one_mem
  have hg₂K : g₂ ∈ K := by
    rw [Subgroup.mem_comap, MonoidHom.mem_ker.mp (hg_ker g₂ (Or.inl rfl) (Or.inr rfl) rfl)]
    exact H.one_mem
  have hg₁_nc : g₁ ∉ center (ModHeisenberg (p ^ n)) := by
    rw [mem_center_iff]
    intro hxy
    exact pow_pred_ne_zero hp hn hxy.1
  have hK_nc : ¬ K ≤ center (ModHeisenberg (p ^ n)) := fun hZ ↦ hg₁_nc (hZ hg₁K)
  have hI_ne : I ≠ ∅ := fun h0 ↦ hK_nc ((le_center_iff_injectiveSet_eq_empty hp hS hSI).mpr h0)
  have hI_pos : 0 < I.ncard := (Set.ncard_pos (Set.toFinite _)).mpr
    (Set.nonempty_iff_ne_empty.mpr hI_ne)
  have hle2 : I.ncard ≤ 2 := hSI.1.2.1
  by_contra hne2
  have h1 : I.ncard = 1 := by omega
  have hS1 : (nonCentral S).ncard = 1 := (injectiveSet_ncard_eq_one_iff hp hS hSI).mpr h1
  obtain ⟨h₁, hSing⟩ := Set.ncard_eq_one.mp hS1
  let L : Subgroup (ModHeisenberg (p ^ n)) :=
    { carrier := {g : ModHeisenberg (p ^ n) | ∃ k : ℤ, g ~ₕ h₁ ^ k}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro a b ⟨k₁, ha⟩ ⟨k₂, hb⟩
        exact ⟨k₁ + k₂, by rw [zpow_add]; exact equivModCenter_mul ha hb⟩
      inv_mem' := by
        rintro a ⟨k, ha⟩
        exact ⟨-k, by rw [zpow_neg]; exact equivModCenter_inv ha⟩ }
  have hK_le_L : K ≤ L := by
    dsimp only [K]
    rw [← hS.1, Subgroup.closure_le]
    intro s hs
    by_cases hsc : s ∈ center (ModHeisenberg (p ^ n))
    · exact ⟨0, by simpa [equivModCenter_one_iff] using hsc⟩
    · have hs_eq : s = h₁ := by
        have hmem : s ∈ nonCentral S := (mem_nonCentral_iff).mpr ⟨hs, hsc⟩
        rwa [hSing, Set.mem_singleton_iff] at hmem
      exact ⟨1, by simp [hs_eq]⟩
  obtain ⟨k₁, hk₁⟩ := hK_le_L hg₁K
  obtain ⟨k₂, hk₂⟩ := hK_le_L hg₂K
  rw [equivModCenter_iff_eq_xy] at hk₁ hk₂
  obtain ⟨hk₁x, hk₁y⟩ := hk₁
  obtain ⟨hk₂x, hk₂y⟩ := hk₂
  rw [(zpow_xy_eq h₁ k₁).1] at hk₁x
  rw [(zpow_xy_eq h₁ k₁).2] at hk₁y
  rw [(zpow_xy_eq h₁ k₂).1] at hk₂x
  rw [(zpow_xy_eq h₁ k₂).2] at hk₂y
  dsimp only [g₁, g₂] at hk₁x hk₁y hk₂x hk₂y
  have hp_ne : (p : ZMod (p ^ n)) ^ (n - 1) ≠ 0 := pow_pred_ne_zero hp hn
  have hx_ne : h₁.x ≠ 0 := fun hx0 ↦ hp_ne (by simpa [hx0] using hk₁x)
  have hy_ne : h₁.y ≠ 0 := fun hy0 ↦ hp_ne (by simpa [hy0] using hk₂y)
  rcases le_total (zmodPartK h₁.x) (zmodPartK h₁.y) with hxy | hyx
  · obtain ⟨c, hc⟩ := zmod_factor_dvd_of_zmodPartK_le hp hn hx_ne hxy
    have h0 : (p : ZMod (p ^ n)) ^ (n - 1) = 0 := by
      calc (p : ZMod (p ^ n)) ^ (n - 1)
          = (k₂ : ZMod (p ^ n)) * h₁.y := hk₂y
        _ = c * ((k₂ : ZMod (p ^ n)) * h₁.x) := by rw [hc]; ring
        _ = c * 0 := by rw [← hk₂x]
        _ = 0 := mul_zero c
    exact hp_ne h0
  · obtain ⟨c, hc⟩ := zmod_factor_dvd_of_zmodPartK_le hp hn hy_ne hyx
    have h0 : (p : ZMod (p ^ n)) ^ (n - 1) = 0 := by
      calc (p : ZMod (p ^ n)) ^ (n - 1)
          = (k₁ : ZMod (p ^ n)) * h₁.x := hk₁x
        _ = c * ((k₁ : ZMod (p ^ n)) * h₁.y) := by rw [hc]; ring
        _ = c * 0 := by rw [← hk₁y]
        _ = 0 := mul_zero c
    exact hp_ne h0

/-- Common cardinality `|I|` of any injective set `I` for `H ≤ ℋ(p^n)` (returning `0` when
degenerate arguments do not admit an injective set). -/
noncomputable def injectiveCard {p n : ℕ} (H : Subgroup (ModHeisenberg (p ^ n))) : ℕ := by
  classical
  exact if h : ∃ I : Set (ModHeisenberg (p ^ n)), IsInjectiveSetForSubgroup H I then
    h.choose.ncard
  else 0

theorem injectiveCard_def {p n : ℕ} (H : Subgroup (ModHeisenberg (p ^ n))) :
    injectiveCard H = by
      classical
      exact if h : ∃ I : Set (ModHeisenberg (p ^ n)), IsInjectiveSetForSubgroup H I then
        h.choose.ncard
      else 0 := rfl

theorem injectiveCard_eq_ncard {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {H : Subgroup (ModHeisenberg (p ^ n))} {I : Set (ModHeisenberg (p ^ n))}
    (hI : IsInjectiveSetForSubgroup H I) : injectiveCard H = I.ncard := by
  classical
  rw [injectiveCard_def]
  split_ifs with hex
  · exact hex.choose_spec.ncard_eq hp hn hI
  · exact absurd ⟨I, hI⟩ hex

theorem injectiveCard_le_two {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (H : Subgroup (ModHeisenberg (p ^ n))) : injectiveCard H ≤ 2 := by
  obtain ⟨I, S, _, hSI⟩ := exists_isInjectiveSetForSubgroup hp H
  rw [injectiveCard_eq_ncard hp hn ⟨S, ‹_›, hSI⟩]
  exact hSI.1.2.1

/-- **Definition `d:Delta`**: `δ(H) = 3 - |I|` for any `H ≤ ℋ(p^n)` and any injective set `I`
for `H` (well-defined by Corollary `c:InjectiveForSubgroup`, since all injective sets for `H`
have the same cardinality). -/
noncomputable def delta {p n : ℕ} (H : Subgroup (ModHeisenberg (p ^ n))) : ℕ :=
  3 - injectiveCard H

theorem delta_def {p n : ℕ} (H : Subgroup (ModHeisenberg (p ^ n))) :
    delta H = 3 - injectiveCard H := rfl

theorem delta_eq_three_sub_ncard {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    {H : Subgroup (ModHeisenberg (p ^ n))} {I : Set (ModHeisenberg (p ^ n))}
    (hI : IsInjectiveSetForSubgroup H I) : delta H = 3 - I.ncard := by
  rw [delta_def, injectiveCard_eq_ncard hp hn hI]

theorem one_le_delta {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (H : Subgroup (ModHeisenberg (p ^ n))) : 1 ≤ delta H := by
  rw [delta_def]
  have hle := injectiveCard_le_two hp hn H
  omega

theorem delta_le_three {p n : ℕ} (H : Subgroup (ModHeisenberg (p ^ n))) : delta H ≤ 3 := by
  rw [delta_def]; omega

/-- **Lemma `post-main`**: for every prime `p`, `n ≥ 1`, and `H ≤ ℋ(p^n)`,
`|C(H)| = p^{δ(H)} |C(q(H))|`. -/
theorem card_centralizer_eq_pow_delta_mul {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (H : Subgroup (ModHeisenberg (p ^ n))) :
    Nat.card ↥(centralizer (H : Set (ModHeisenberg (p ^ n)))) =
      p ^ delta H * Nat.card ↥(centralizer (H.map (heisenbergProj p n) :
        Set (ModHeisenberg (p ^ (n - 1))))) := by
  obtain ⟨S, hS⟩ := exists_specialGenSet hp H
  obtain ⟨I, hI⟩ := exists_isInjectiveSet hp S
  have hdelta : delta H = 3 - I.ncard := delta_eq_three_sub_ncard hp hn ⟨S, hS, hI⟩
  have hle2 : I.ncard ≤ 2 := hI.1.2.1
  have hsum : I.ncard + delta H = 3 := by omega
  have hmain := (card_pseudocentralizer_of_isInjectiveSet hp hn hS hI).1
  have hP4 := card_pseudocentralizer_heisenbergProj hp hn H
  have hmul :
      p ^ I.ncard * Nat.card ↥(centralizer (H : Set (ModHeisenberg (p ^ n)))) =
        p ^ I.ncard * (p ^ delta H * Nat.card ↥(centralizer (H.map (heisenbergProj p n) :
          Set (ModHeisenberg (p ^ (n - 1)))))) := by
    rw [← hmain, hP4, ← mul_assoc, ← pow_add, hsum]
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos I.ncard) hmul

end SubgroupInjectiveSetsAndDelta

end Papers.arxiv_2405_07080
