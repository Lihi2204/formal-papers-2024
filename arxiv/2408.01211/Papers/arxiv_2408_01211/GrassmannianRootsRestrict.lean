module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Jun Yan, "Descents and
   inversions in powers of permutations", arXiv:2408.01211, https://arxiv.org/abs/2408.01211.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.GrassmannianCycle
public import Papers.arxiv_2408_01211.GrassmannianRootsCompose
import Mathlib.GroupTheory.Perm.Cycle.Factors
import TauCeti.GroupTheory.Perm.PermCongr

/-!
# Order-preserving cycle restriction for Grassmannian $k$-th roots

This module defines the target sets (`grassmannianRootFinset`, `grassmannianCycleFinset`,
`grassmannianRootSolFinset`), the canonical enumeration `grassmannianCycleEquiv` of Grassmannian
$d$-cycles, the order-preserving restriction `restrictPerm` of a permutation to an invariant
subset, and the forward cycle-type multiplicity map `rootToSol` for Theorem 1.4
(`\label{thr:Grassmanianqthpower}`) of Stijn Cambie and Jun Yan,
*"Descents and inversions in powers of permutations"* (`arXiv:2408.01211v2`).
-/

@[expose] public section

namespace Papers.arxiv_2408_01211

open Equiv

/-! ### Target sets and solution spaces -/

/-- The finite set of Grassmannian permutations $\pi \in \mathfrak{S}_n$ satisfying
$\pi(0) \neq 0$, $\pi(n - 1) \neq n - 1$ (when $n > 0$), and $\pi^k = 1$. -/
def grassmannianRootFinset (n k : ℕ) : Finset (Perm (Fin n)) :=
  Finset.univ.filter fun π : Perm (Fin n) ↦
    π.descentCount ≤ 1 ∧
      (∀ h : 0 < n, π ⟨0, h⟩ ≠ ⟨0, h⟩) ∧
      (∀ h : 0 < n, π ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ ≠
        ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩) ∧
      π ^ k = 1

@[simp]
lemma mem_grassmannianRootFinset_iff {n k : ℕ} {π : Perm (Fin n)} :
    π ∈ grassmannianRootFinset n k ↔
      π.descentCount ≤ 1 ∧
        (∀ h : 0 < n, π ⟨0, h⟩ ≠ ⟨0, h⟩) ∧
        (∀ h : 0 < n, π ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩ ≠
          ⟨n - 1, Nat.sub_lt h Nat.zero_lt_one⟩) ∧
        π ^ k = 1 := by
  simp [grassmannianRootFinset]

attribute [local instance] Equiv.Perm.instDecidableIsCycle

/-- The finite set of Grassmannian full $d$-cycles in $\mathfrak{S}_d$. -/
def grassmannianCycleFinset (d : ℕ) : Finset (Perm (Fin d)) :=
  Finset.univ.filter fun c : Perm (Fin d) ↦
    c.IsCycle ∧ c.support.card = d ∧ c.descentCount ≤ 1

/-- Index set $\{(d, i) : d \in \mathcal{D}_k,\ 0 \le i < N_d\}$ indexing the variables
$x_{d, i}$ in Theorem 1.4 (`\label{thr:Grassmanianqthpower}`). -/
abbrev GrassmannianRootIndex (k : ℕ) : Type :=
  (d : k.divisors.erase 1) × Fin (Perm.grassmannianCycleCount d.1)

/-- The finite set of non-negative integer solutions $x = (x_{d, i})$ to
$\sum_{d \in \mathcal{D}_k} d \sum_{i = 1}^{N_d} x_{d, i} = n$. -/
def grassmannianRootSolFinset (n k : ℕ) : Finset (GrassmannianRootIndex k → ℕ) :=
  (Fintype.piFinset fun _ : GrassmannianRootIndex k ↦ Finset.range (n + 1)).filter fun x ↦
    ∑ p : GrassmannianRootIndex k, p.1.1 * x p = n

lemma two_le_of_mem_divisors_erase_one {k d : ℕ} (hd : d ∈ k.divisors.erase 1) : 2 ≤ d := by
  have hd_mem : d ∈ k.divisors := Finset.mem_of_mem_erase hd
  have hd_ne_one : d ≠ 1 := (Finset.mem_erase.mp hd).1
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd_mem
  omega

@[simp]
lemma mem_grassmannianRootSolFinset_iff {n k : ℕ} {x : GrassmannianRootIndex k → ℕ} :
    x ∈ grassmannianRootSolFinset n k ↔ ∑ p : GrassmannianRootIndex k, p.1.1 * x p = n := by
  simp only [grassmannianRootSolFinset, Finset.mem_filter, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hsum p
  have hp2 : 2 ≤ p.1.1 := two_le_of_mem_divisors_erase_one p.1.2
  have hle : x p ≤ ∑ q : GrassmannianRootIndex k, q.1.1 * x q := by
    calc x p ≤ p.1.1 * x p := Nat.le_mul_of_pos_left _ (by omega)
      _ ≤ ∑ q : GrassmannianRootIndex k, q.1.1 * x q :=
        Finset.single_le_sum (f := fun q : GrassmannianRootIndex k ↦ q.1.1 * x q)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ p)
  omega

@[simp]
lemma card_grassmannianCycleFinset (d : ℕ) :
    (grassmannianCycleFinset d).card = Perm.grassmannianCycleCount d := by
  rw [Perm.grassmannianCycleCount_def, grassmannianCycleFinset]

/-- One-line tuple encoding `(c 0, c 1, ..., c (d - 1))` of a permutation `c : Perm (Fin d)`
used as an injective key for ordering Grassmannian $d$-cycles. -/
def permTupleKey {d : ℕ} (c : Perm (Fin d)) : List (Fin d) :=
  List.ofFn c

lemma permTupleKey_injective (d : ℕ) : Function.Injective (@permTupleKey d) :=
  fun _ _ h ↦ DFunLike.ext' (List.ofFn_injective h)

/-- Canonical order-based enumeration of the $N_d$ Grassmannian full $d$-cycles. -/
noncomputable def grassmannianCycleEquiv (d : ℕ) :
    Fin (Perm.grassmannianCycleCount d) ≃
      {c : Perm (Fin d) // c.IsCycle ∧ c.support.card = d ∧ c.descentCount ≤ 1} :=
  let keys : Finset (List (Fin d)) := (grassmannianCycleFinset d).image permTupleKey
  have hcard_keys : keys.card = Perm.grassmannianCycleCount d := by
    rw [Finset.card_image_of_injective _ (permTupleKey_injective d),
      card_grassmannianCycleFinset]
  let eKey : grassmannianCycleFinset d ≃ keys :=
    { toFun := fun c ↦ ⟨permTupleKey c.1, Finset.mem_image_of_mem _ c.2⟩
      invFun := fun k ↦
        have hk := Finset.mem_image.mp k.2
        ⟨Classical.choose hk, (Classical.choose_spec hk).1⟩
      left_inv := fun c ↦ by
        apply Subtype.ext
        have hk := Finset.mem_image.mp (Finset.mem_image_of_mem permTupleKey c.2)
        exact permTupleKey_injective d (Classical.choose_spec hk).2
      right_inv := fun k ↦ by
        apply Subtype.ext
        exact (Classical.choose_spec (Finset.mem_image.mp k.2)).2 }
  ((keys.orderIsoOfFin hcard_keys).toEquiv.trans eKey.symm).trans
    (Equiv.subtypeEquivRight fun c ↦ by simp [grassmannianCycleFinset])

/-- The canonical Grassmannian full cycle corresponding to index $p = (d, i)$. -/
noncomputable def cycleOfIndex {k : ℕ} (p : GrassmannianRootIndex k) : Perm (Fin p.1.1) :=
  (grassmannianCycleEquiv p.1.1 p.2).1

lemma cycleOfIndex_isCycle {k : ℕ} (p : GrassmannianRootIndex k) :
    (cycleOfIndex p).IsCycle :=
  (grassmannianCycleEquiv p.1.1 p.2).2.1

lemma cycleOfIndex_card {k : ℕ} (p : GrassmannianRootIndex k) :
    (cycleOfIndex p).support.card = p.1.1 :=
  (grassmannianCycleEquiv p.1.1 p.2).2.2.1

lemma cycleOfIndex_descentCount {k : ℕ} (p : GrassmannianRootIndex k) :
    (cycleOfIndex p).descentCount ≤ 1 :=
  (grassmannianCycleEquiv p.1.1 p.2).2.2.2

lemma cycleOfIndex_apply_ne_self {k : ℕ} (p : GrassmannianRootIndex k) (x : Fin p.1.1) :
    cycleOfIndex p x ≠ x :=
  Perm.apply_ne_self_of_card_support (cycleOfIndex_card p) x

lemma cycleOfIndex_pow_eq_one {k : ℕ} (p : GrassmannianRootIndex k) :
    cycleOfIndex p ^ k = 1 := by
  have hdvd : p.1.1 ∣ k := Nat.dvd_of_mem_divisors (Finset.mem_of_mem_erase p.1.2)
  rw [← orderOf_dvd_iff_pow_eq_one, (cycleOfIndex_isCycle p).orderOf, cycleOfIndex_card p]
  exact hdvd

lemma cycleOfIndex_injective {k : ℕ} {p q : GrassmannianRootIndex k}
    (hd : p.1.1 = q.1.1)
    (hc : (finCongr hd).permCongr (cycleOfIndex p) = cycleOfIndex q) : p = q := by
  have hp1 : p.1 = q.1 := Subtype.ext hd
  rcases p with ⟨dp, ip⟩
  rcases q with ⟨dq, iq⟩
  dsimp only at hp1
  subst hp1
  have hc' : cycleOfIndex ⟨dp, ip⟩ = cycleOfIndex ⟨dp, iq⟩ := by
    ext x
    have h1 := congrArg Fin.val (congrFun (congrArg DFunLike.coe hc) x)
    simpa [Equiv.permCongr_apply] using h1
  have hi : ip = iq := (grassmannianCycleEquiv dp.1).injective (Subtype.ext hc')
  subst hi
  rfl

/-! ### Order-preserving restriction to an invariant subset -/

lemma mem_iff_mem_of_mapsTo {α : Type*} (π : Perm α)
    (S : Finset α) (hS : ∀ x ∈ S, π x ∈ S) (x : α) : π x ∈ S ↔ x ∈ S := by
  classical
  have himg : S.image π = S := by
    refine Finset.eq_of_subset_of_card_le ?_ ?_
    · intro y hy
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
      exact hS z hz
    · rw [Finset.card_image_of_injective _ π.injective]
  refine ⟨fun hx ↦ ?_, hS x⟩
  rw [← himg] at hx
  obtain ⟨z, hz, hzx⟩ := Finset.mem_image.mp hx
  exact π.injective hzx ▸ hz

/-- Order-preserving restriction of a permutation $\pi \in \mathfrak{S}_n$ to a $\pi$-invariant
subset $S \subseteq \mathrm{Fin}\ n$, identified with $\mathrm{Fin}\ |S|$ via the unique
order isomorphism `S.orderIsoOfFin rfl`. -/
noncomputable def restrictPerm {n : ℕ} (π : Perm (Fin n)) (S : Finset (Fin n))
    (hS : ∀ x ∈ S, π x ∈ S) : Perm (Fin S.card) :=
  (S.orderIsoOfFin rfl).toEquiv.symm.permCongr
    (π.subtypePerm (mem_iff_mem_of_mapsTo π S hS))

lemma orderIsoOfFin_restrictPerm {n : ℕ} (π : Perm (Fin n)) (S : Finset (Fin n))
    (hS : ∀ x ∈ S, π x ∈ S) (i : Fin S.card) :
    (S.orderIsoOfFin rfl (restrictPerm π S hS i)).1 =
      π (S.orderIsoOfFin rfl i).1 := by
  simp [restrictPerm]

lemma restrictPerm_descentCount_le_one {n : ℕ} {π : Perm (Fin n)} (hπ : π.descentCount ≤ 1)
    (S : Finset (Fin n)) (hS : ∀ x ∈ S, π x ∈ S) :
    (restrictPerm π S hS).descentCount ≤ 1 := by
  have aux : ∀ d (hd : S.card = d) (σ : Perm (Fin d)),
      (∀ i, (S.orderIsoOfFin hd (σ i)).1 = π (S.orderIsoOfFin hd i).1) →
      σ.descentCount ≤ 1 := by
    rintro (_ | m) hcard σ hσ
    · have : σ = 1 := Subsingleton.elim _ _
      simp [this]
    · rw [Perm.descentCount_succ_eq_card_filter, Finset.card_le_one]
      rcases hn : n with _ | n'
      · subst hn
        have hsub : S.card ≤ (Finset.univ : Finset (Fin 0)).card := Finset.card_le_univ S
        rw [Finset.card_univ, Fintype.card_fin] at hsub
        omega
      · subst hn
        obtain ⟨t, ht_le, ht_gt⟩ :
            ∃ t : Fin (n' + 1),
              (∀ a b : Fin (n' + 1), a ≤ t → b ≤ t → a < b → π a < π b) ∧
              (∀ a b : Fin (n' + 1), t < a → t < b → a < b → π a < π b) := by
          rcases Nat.eq_zero_or_pos π.descentCount with h0 | h1
          · refine ⟨Fin.last n', fun a b _ _ hab ↦ ?_, fun a _ hta _ _ ↦
              absurd hta (not_lt.mpr (Fin.le_last a))⟩
            rw [Perm.descentCount_succ_eq_card_filter, Finset.card_eq_zero,
              Finset.filter_eq_empty_iff] at h0
            have hstrict : StrictMono π := Fin.strictMono_iff_lt_succ.mpr fun i ↦
              lt_of_le_of_ne (not_lt.mp (h0 (Finset.mem_univ i)))
                (π.injective.ne i.castSucc_lt_succ.ne)
            exact hstrict hab
          · have heq1 : π.descentCount = 1 := by omega
            rw [Perm.descentCount_succ_eq_card_filter, Finset.card_eq_one] at heq1
            obtain ⟨t, ht_filt⟩ := heq1
            have ht_des : π t.succ < π t.castSucc := by
              have hm : t ∈ Finset.univ.filter (fun i : Fin n' ↦ π i.succ < π i.castSucc) := by
                rw [ht_filt]; exact Finset.mem_singleton_self t
              exact (Finset.mem_filter.mp hm).2
            refine ⟨t.castSucc, fun a b ha hb hab ↦ ?_, fun a b ha hb hab ↦ ?_⟩
            · exact strictMono_le_of_descentCount_le_one hπ ht_des ha hb hab
            · exact strictMono_ge_of_descentCount_le_one hπ ht_des
                (Fin.castSucc_lt_iff_succ_le.mp ha) (Fin.castSucc_lt_iff_succ_le.mp hb) hab
        let ι : Fin (m + 1) ≃o S := S.orderIsoOfFin hcard
        intro i hi j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        have h_bracket : ∀ u : Fin m,
            σ u.succ < σ u.castSucc →
              (ι u.castSucc).1 ≤ t ∧ t < (ι u.succ).1 := by
          intro u hu
          have hu' : (ι (σ u.succ)).1 < (ι (σ u.castSucc)).1 :=
            Subtype.coe_lt_coe.mpr (ι.lt_iff_lt.mpr hu)
          rw [hσ u.succ, hσ u.castSucc] at hu'
          have hub : (ι u.castSucc).1 < (ι u.succ).1 :=
            Subtype.coe_lt_coe.mpr (ι.lt_iff_lt.mpr (Fin.castSucc_lt_succ))
          refine ⟨?_, ?_⟩
          · by_contra hnot
            push Not at hnot
            exact lt_asymm hu' (ht_gt _ _ hnot (lt_trans hnot hub) hub)
          · by_contra hnot
            push Not at hnot
            exact lt_asymm hu' (ht_le _ _ (le_trans hub.le hnot) hnot hub)
        obtain ⟨hi_le, hi_gt⟩ := h_bracket i hi
        obtain ⟨hj_le, hj_gt⟩ := h_bracket j hj
        by_contra hne
        rcases lt_or_gt_of_ne hne with hij | hji
        · have hstep : (ι i.succ).1 ≤ (ι j.castSucc).1 :=
            Subtype.coe_le_coe.mpr (ι.le_iff_le.mpr (Fin.succ_le_castSucc_iff.mpr hij))
          exact not_lt.mpr (le_trans hstep hj_le) hi_gt
        · have hstep : (ι j.succ).1 ≤ (ι i.castSucc).1 :=
            Subtype.coe_le_coe.mpr (ι.le_iff_le.mpr (Fin.succ_le_castSucc_iff.mpr hji))
          exact not_lt.mpr (le_trans hstep hi_le) hj_gt
  exact aux S.card rfl (restrictPerm π S hS) (orderIsoOfFin_restrictPerm π S hS)

lemma restrictPerm_cycle_isCycle {n : ℕ} {π : Perm (Fin n)} {c : Perm (Fin n)}
    (hc : c ∈ π.cycleFactorsFinset) :
    let hS : ∀ x ∈ c.support, π x ∈ c.support := by
      intro x hx
      rw [← (Perm.mem_cycleFactorsFinset_iff.mp hc).2 x hx]
      exact Perm.apply_mem_support.mpr hx
    (restrictPerm π c.support hS).IsCycle ∧
      (restrictPerm π c.support hS).support.card = c.support.card := by
  intro hS
  obtain ⟨hcyc, hact⟩ := Perm.mem_cycleFactorsFinset_iff.mp hc
  let ι : Fin c.support.card ≃o c.support := c.support.orderIsoOfFin rfl
  let r := restrictPerm π c.support hS
  have hr_act : ∀ i : Fin c.support.card, (ι (r i)).1 = c (ι i).1 := by
    intro i
    rw [orderIsoOfFin_restrictPerm]
    exact (hact _ (ι i).2).symm
  obtain ⟨x₀, hx₀⟩ := hcyc.nonempty_support
  let i₀ : Fin c.support.card := ι.symm ⟨x₀, hx₀⟩
  have hsupp_eq : r.support = Finset.univ := by
    ext i
    simp only [Perm.mem_support, Finset.mem_univ, iff_true]
    intro hfix
    have hfix' : c (ι i).1 = (ι i).1 := by
      rw [← hr_act i, hfix]
    exact (Perm.mem_support.mp (ι i).2) hfix'
  refine ⟨⟨i₀, ?_, fun i _ ↦ ?_⟩, ?_⟩
  · intro hfix
    have hfix' : c x₀ = x₀ := by
      have h1 := hr_act i₀
      rw [hfix] at h1
      simpa [i₀] using h1.symm
    exact (Perm.mem_support.mp hx₀) hfix'
  · obtain ⟨k, hk⟩ := hcyc.sameCycle (Perm.mem_support.mp hx₀)
      (Perm.mem_support.mp (ι i).2)
    have hpow : ∀ m : ℕ, (ι ((r ^ m) i₀)).1 = (c ^ m) x₀ := by
      intro m
      induction m with
      | zero => simp [i₀]
      | succ m ihm =>
        rw [pow_succ', Perm.mul_apply, hr_act, ihm, pow_succ', Perm.mul_apply]
    have hord_pos : 0 < orderOf c := orderOf_pos c
    let N : ℕ := k.natAbs
    have hnonneg : 0 ≤ k + (N * orderOf c : ℕ) := by
      have h1 : (k.natAbs : ℤ) ≤ N * orderOf c := by
        exact_mod_cast Nat.le_mul_of_pos_right k.natAbs hord_pos
      omega
    let m : ℕ := (k + (N * orderOf c : ℕ)).toNat
    have hm_eq : (m : ℤ) = k + (N * orderOf c : ℕ) := Int.toNat_of_nonneg hnonneg
    refine ⟨(m : ℤ), ?_⟩
    apply ι.injective
    ext
    rw [zpow_natCast, hpow m]
    have hc_pow : (c ^ m) x₀ = (c ^ (m : ℤ)) x₀ := by simp
    rw [hc_pow, hm_eq, zpow_add, Perm.mul_apply, zpow_natCast, mul_comm N, pow_mul,
      pow_orderOf_eq_one, one_pow, Perm.one_apply, hk]
  · rw [hsupp_eq, Finset.card_univ, Fintype.card_fin]

/-! ### Forward map from Grassmannian $k$-th roots to solutions -/

lemma no_fixedPoints_of_mem_grassmannianRootFinset {n k : ℕ} {π : Perm (Fin n)}
    (hπ : π ∈ grassmannianRootFinset n k) (x : Fin n) : π x ≠ x := by
  simp only [grassmannianRootFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
  rcases n with _ | m
  · exact Fin.elim0 x
  · exact (grassmannian_no_fixedPoints_iff hπ.1).mp
      ⟨fun _ ↦ hπ.2.1 (Nat.succ_pos m), fun _ ↦ hπ.2.2.1 (Nat.succ_pos m)⟩ x

lemma cycle_card_mem_divisors_erase_one {n k : ℕ} (hk : 0 < k) {π : Perm (Fin n)}
    (hπ : π ∈ grassmannianRootFinset n k) {c : Perm (Fin n)}
    (hc : c ∈ π.cycleFactorsFinset) : c.support.card ∈ k.divisors.erase 1 := by
  have hπ' := hπ
  simp only [grassmannianRootFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hπ'
  obtain ⟨hcyc, hact⟩ := Perm.mem_cycleFactorsFinset_iff.mp hc
  have htwo : 2 ≤ c.support.card := hcyc.two_le_card_support
  obtain ⟨x₀, hx₀⟩ := hcyc.nonempty_support
  have hpow : ∀ m : ℕ, (c ^ m) x₀ ∈ c.support ∧ (c ^ m) x₀ = (π ^ m) x₀ := by
    intro m
    induction m with
    | zero => exact ⟨hx₀, rfl⟩
    | succ m ihm =>
      rw [pow_succ', Perm.mul_apply, pow_succ', Perm.mul_apply]
      refine ⟨Perm.apply_mem_support.mpr ihm.1, ?_⟩
      rw [hact _ ihm.1, ihm.2]
  have hck_x₀ : (c ^ k) x₀ = x₀ := by
    rw [(hpow k).2, hπ'.2.2.2, Perm.one_apply]
  have hck_one : c ^ k = 1 := by
    ext y
    by_cases hy : y ∈ c.support
    · obtain ⟨m, hm⟩ := hcyc.sameCycle (Perm.mem_support.mp hx₀) (Perm.mem_support.mp hy)
      rw [← hm, ← Perm.mul_apply, ← zpow_natCast, ← zpow_add, add_comm, zpow_add,
        Perm.mul_apply, zpow_natCast, hck_x₀, hm, Perm.one_apply]
    · have hfix : c y = y := Classical.not_not.mp (mt Perm.mem_support.mpr hy)
      rw [Perm.pow_apply_eq_self_of_apply_eq_self hfix, Perm.one_apply]
  have hdvd : c.support.card ∣ k := by
    rw [← hcyc.orderOf, orderOf_dvd_iff_pow_eq_one]
    exact hck_one
  rw [Finset.mem_erase, Nat.mem_divisors]
  exact ⟨by omega, hdvd, hk.ne'⟩

/-- The canonical index $(d, i) \in \mathcal{D}_k \times \mathrm{Fin}\ N_d$ of a cycle factor
$c \in \pi.\mathrm{cycleFactorsFinset}$ of a Grassmannian $k$-th root $\pi$. -/
noncomputable def cycleIndex {n k : ℕ} (hk : 0 < k) {π : Perm (Fin n)}
    (hπ : π ∈ grassmannianRootFinset n k) {c : Perm (Fin n)}
    (hc : c ∈ π.cycleFactorsFinset) : GrassmannianRootIndex k :=
  have hd : c.support.card ∈ k.divisors.erase 1 := cycle_card_mem_divisors_erase_one hk hπ hc
  have hS : ∀ x ∈ c.support, π x ∈ c.support := by
    intro x hx
    rw [← (Perm.mem_cycleFactorsFinset_iff.mp hc).2 x hx]
    exact Perm.apply_mem_support.mpr hx
  have hπ_des : π.descentCount ≤ 1 := by
    simp only [grassmannianRootFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    exact hπ.1
  have hr_cyc := restrictPerm_cycle_isCycle hc
  have hr_des := restrictPerm_descentCount_le_one hπ_des c.support hS
  ⟨⟨c.support.card, hd⟩,
    (grassmannianCycleEquiv c.support.card).symm
      ⟨restrictPerm π c.support hS, hr_cyc.1, hr_cyc.2, hr_des⟩⟩

lemma restrictPerm_eq_cycleOfIndex {n k : ℕ} (hk : 0 < k) {π : Perm (Fin n)}
    (hπ : π ∈ grassmannianRootFinset n k) {c : Perm (Fin n)}
    (hc : c ∈ π.cycleFactorsFinset) :
    have hS : ∀ x ∈ c.support, π x ∈ c.support := by
      intro x hx
      rw [← (Perm.mem_cycleFactorsFinset_iff.mp hc).2 x hx]
      exact Perm.apply_mem_support.mpr hx
    restrictPerm π c.support hS = cycleOfIndex (cycleIndex hk hπ hc) := by
  intro hS
  have hπ_des : π.descentCount ≤ 1 := by
    simp only [grassmannianRootFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hπ
    exact hπ.1
  let val : {c' : Perm (Fin c.support.card) //
      c'.IsCycle ∧ c'.support.card = c.support.card ∧ c'.descentCount ≤ 1} :=
    ⟨restrictPerm π c.support hS, (restrictPerm_cycle_isCycle hc).1,
      (restrictPerm_cycle_isCycle hc).2, restrictPerm_descentCount_le_one hπ_des c.support hS⟩
  exact (congrArg Subtype.val ((grassmannianCycleEquiv c.support.card).apply_symm_apply val)).symm

/-- Count of cycle factors of $\pi$ of each Grassmannian cycle type $(d, i)$. -/
noncomputable def rootToSolFun {n k : ℕ} (hk : 0 < k) {π : Perm (Fin n)}
    (hπ : π ∈ grassmannianRootFinset n k) (p : GrassmannianRootIndex k) : ℕ :=
  (π.cycleFactorsFinset.attach.filter fun c ↦ cycleIndex hk hπ c.2 = p).card

lemma rootToSolFun_def {n k : ℕ} (hk : 0 < k) {π : Perm (Fin n)}
    (hπ : π ∈ grassmannianRootFinset n k) (p : GrassmannianRootIndex k) :
    rootToSolFun hk hπ p =
      (π.cycleFactorsFinset.attach.filter fun c ↦ cycleIndex hk hπ c.2 = p).card :=
  rfl

lemma cycleFactorsFinset_pairwiseDisjoint_support {n : ℕ} (π : Perm (Fin n)) :
    (π.cycleFactorsFinset : Set (Perm (Fin n))).PairwiseDisjoint Perm.support := by
  intro c₁ hc₁ c₂ hc₂ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  apply hne
  rw [Perm.cycle_is_cycleOf hx₁ hc₁, Perm.cycle_is_cycleOf hx₂ hc₂]

lemma biUnion_cycleFactorsFinset_support {n : ℕ} (π : Perm (Fin n)) :
    π.cycleFactorsFinset.biUnion Perm.support = π.support := by
  ext x
  simp only [Finset.mem_biUnion, Perm.mem_support]
  refine ⟨fun ⟨c, hc, hcx⟩ ↦ ?_, fun hx ↦ ?_⟩
  · rw [← (Perm.mem_cycleFactorsFinset_iff.mp hc).2 x (Perm.mem_support.mpr hcx)]
    exact hcx
  · refine ⟨π.cycleOf x, Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr (Perm.mem_support.mpr hx), ?_⟩
    rw [← Perm.mem_support]
    exact (Perm.mem_support_cycleOf_iff' hx).mpr (Perm.SameCycle.refl π x)

lemma sum_rootToSolFun_eq {n k : ℕ} (hk : 0 < k) {π : Perm (Fin n)}
    (hπ : π ∈ grassmannianRootFinset n k) :
    ∑ p : GrassmannianRootIndex k, p.1.1 * rootToSolFun hk hπ p = n := by
  have h1 : ∀ p : GrassmannianRootIndex k,
      p.1.1 * rootToSolFun hk hπ p =
        ∑ c ∈ π.cycleFactorsFinset.attach.filter (fun c ↦ cycleIndex hk hπ c.2 = p),
          c.1.support.card := by
    intro p
    rw [rootToSolFun, mul_comm]
    symm
    refine Finset.sum_const_nat fun c hc ↦ ?_
    have hp := (Finset.mem_filter.mp hc).2
    exact congrArg (fun q : GrassmannianRootIndex k ↦ q.1.1) hp
  simp_rw [h1]
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
  have hatt : ∑ c ∈ π.cycleFactorsFinset.attach, c.1.support.card =
      ∑ c ∈ π.cycleFactorsFinset, c.support.card :=
    Finset.sum_attach π.cycleFactorsFinset (fun c ↦ c.support.card)
  rw [hatt, ← Finset.card_biUnion (cycleFactorsFinset_pairwiseDisjoint_support π),
    biUnion_cycleFactorsFinset_support π]
  have hsupp : π.support = Finset.univ := by
    ext x
    simp [Perm.mem_support, no_fixedPoints_of_mem_grassmannianRootFinset hπ x]
  rw [hsupp, Finset.card_univ, Fintype.card_fin]

/-- Forward map from `grassmannianRootFinset n k` to `grassmannianRootSolFinset n k`. -/
noncomputable def rootToSol {n k : ℕ} (hk : 0 < k) (π : grassmannianRootFinset n k) :
    grassmannianRootSolFinset n k :=
  ⟨rootToSolFun hk π.2, mem_grassmannianRootSolFinset_iff.mpr (sum_rootToSolFun_eq hk π.2)⟩

end Papers.arxiv_2408_01211
