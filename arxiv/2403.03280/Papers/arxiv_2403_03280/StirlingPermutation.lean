module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Parking Functions and Stirling Permutations

Self-contained foundational API for parking functions (`Combinatorics.IsParkingFunction`,
`Combinatorics.parkCar?`, `Combinatorics.parkingOutcome`, `Combinatorics.IsLuckyCar`,
`Combinatorics.carDisplacement`, `Combinatorics.totalDisplacement`) and Stirling permutations
(`Combinatorics.IsStirlingPermutation`, `Combinatorics.StirlingPermutation`, `firstPos`,
`secondPos`, `IsFirstOcc`, `IsSecondOcc`, `toParking`, `canonStirling`, `insertPair`,
`insertPairEquiv`) in the `Combinatorics` namespace.
-/

public section

namespace Combinatorics

/-! ### Parking Functions -/

/-- A preference vector `f : Fin m → Fin m` is a *parking function* if for every `k : Fin m`, at
least `k + 1` cars prefer spots `≤ k`. -/
@[expose] def IsParkingFunction {m : ℕ} (f : Fin m → Fin m) : Prop :=
  ∀ k : Fin m, k.1 + 1 ≤ (Finset.univ.filter fun i : Fin m ↦ (f i).1 ≤ k.1).card

/-- Being a parking function is invariant under permuting the cars. -/
theorem isParkingFunction_comp_equiv {m : ℕ} (f : Fin m → Fin m) (σ : Equiv.Perm (Fin m)) :
    IsParkingFunction (f ∘ σ) ↔ IsParkingFunction f := by
  have hcard : ∀ k : Fin m, (Finset.univ.filter fun i : Fin m ↦ (f (σ i)).1 ≤ k.1).card =
      (Finset.univ.filter fun i : Fin m ↦ (f i).1 ≤ k.1).card := fun k ↦
    Finset.card_bij (fun i _ ↦ σ i)
      (fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ _ _ h ↦ σ.injective h)
      (fun j hj ↦ ⟨σ.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa using (Finset.mem_filter.mp hj).2⟩, σ.apply_symm_apply j⟩)
  constructor <;> intro hf k
  · exact hcard k ▸ hf k
  · exact (hcard k).symm ▸ hf k

/-- Find the least spot `≥ start` in `Fin m` not in `used`. -/
@[expose] def firstFreeSpot (m : ℕ) (used : List ℕ) (start : ℕ) : Option (Fin m) :=
  let rec go (s fuel : ℕ) : Option (Fin m) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      if h : s < m then
        if s ∈ used then go (s + 1) fuel else some ⟨s, h⟩
      else none
  go start (m - start)

private theorem firstFreeSpot_go_eq {m : ℕ} (used : List ℕ) :
    ∀ (fuel s : ℕ), s + fuel = m →
      match firstFreeSpot.go m used s fuel with
      | some p => s ≤ p.1 ∧ p.1 ∉ used ∧ ∀ t : Fin m, s ≤ t.1 → t.1 < p.1 → t.1 ∈ used
      | none => ∀ t : Fin m, s ≤ t.1 → t.1 ∈ used := by
  intro fuel
  induction fuel with
  | zero =>
    intro s hs
    simp only [firstFreeSpot.go]
    intro t ht
    omega
  | succ fuel ih =>
    intro s hs
    simp only [firstFreeSpot.go]
    have hsm : s < m := by omega
    simp only [hsm, ↓reduceDIte]
    by_cases hmem : s ∈ used
    · simp only [hmem, ↓reduceIte]
      have hrec := ih (s + 1) (by omega)
      cases hgo : firstFreeSpot.go m used (s + 1) fuel with
      | none =>
        rw [hgo] at hrec
        intro t ht
        rcases eq_or_lt_of_le ht with rfl | hlt
        · exact hmem
        · exact hrec t hlt
      | some p =>
        rw [hgo] at hrec
        refine ⟨by omega, hrec.2.1, fun t hst htp ↦ ?_⟩
        rcases eq_or_lt_of_le hst with rfl | hlt
        · exact hmem
        · exact hrec.2.2 t hlt htp
    · simp only [hmem, ↓reduceIte]
      exact ⟨le_rfl, not_false, fun t hst hts ↦ by omega⟩

private theorem firstFreeSpot_spec {m : ℕ} (used : List ℕ) (start : Fin m) :
    match firstFreeSpot m used start.1 with
    | some p => start ≤ p ∧ p.1 ∉ used ∧ ∀ t : Fin m, start ≤ t → t < p → t.1 ∈ used
    | none => ∀ t : Fin m, start ≤ t → t.1 ∈ used := by
  have h := firstFreeSpot_go_eq (m := m) used (m - start.1) start.1 (by omega)
  change match firstFreeSpot.go m used start.1 (m - start.1) with | some p => _ | none => _
  cases hgo : firstFreeSpot.go m used start.1 (m - start.1) with
  | none =>
    rw [hgo] at h
    exact fun t ht ↦ h t ht
  | some p =>
    rw [hgo] at h
    exact ⟨h.1, h.2.1, fun t hst htp ↦ h.2.2 t hst htp⟩

/-- Run greedy parking on cars `0, ..., k - 1`, returning the list of occupied spots in reverse
order (if all succeeded). -/
@[expose] def parkPrefix? {m : ℕ} (f : Fin m → Fin m) : ℕ → Option (List ℕ)
  | 0 => some []
  | k + 1 =>
    if hk : k < m then
      match parkPrefix? f k with
      | none => none
      | some used =>
        match firstFreeSpot m used (f ⟨k, hk⟩).1 with
        | none => none
        | some p => some (p.1 :: used)
    else none

/-- Computable greedy parking position of car `i` under preference vector `f`. -/
@[expose] def parkCar? {m : ℕ} (f : Fin m → Fin m) (i : Fin m) : Option (Fin m) :=
  match parkPrefix? f i.1 with
  | none => none
  | some used => firstFreeSpot m used (f i).1

private theorem parkPrefix?_sublist {m : ℕ} (f : Fin m → Fin m) :
    ∀ {a b : ℕ} {ua ub : List ℕ}, a ≤ b →
      parkPrefix? f a = some ua → parkPrefix? f b = some ub →
      ∀ x ∈ ua, x ∈ ub := by
  intro a b
  induction b with
  | zero =>
    intro ua ub hab ha hb
    have : a = 0 := by omega
    subst this; rw [ha] at hb; cases hb; exact fun _ h ↦ h
  | succ b ih =>
    intro ua ub hab ha hb
    rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [ha] at hb; cases hb; exact fun _ h ↦ h
    · simp only [parkPrefix?] at hb
      split_ifs at hb with hbm
      cases hpb : parkPrefix? f b with
      | none => simp [hpb] at hb
      | some ub' =>
        simp only [hpb] at hb
        cases hsp : firstFreeSpot m ub' (f ⟨b, hbm⟩).1 with
        | none => simp [hsp] at hb
        | some q =>
          simp only [hsp, Option.some.injEq] at hb
          subst hb
          intro x hx
          exact List.mem_cons_of_mem _ (ih (by omega) ha hpb x hx)

private theorem parkPrefix?_spec {m : ℕ} {f : Fin m → Fin m} (hf : IsParkingFunction f) :
    ∀ k : ℕ, k ≤ m →
      ∃ used : List ℕ,
        parkPrefix? f k = some used ∧
        used.length = k ∧
        used.Nodup ∧
        (∀ x ∈ used, x < m) ∧
        (∀ j : Fin m, j.1 < k →
          ∃ p : Fin m, parkCar? f j = some p ∧ p.1 ∈ used) ∧
        (∀ x : Fin m, x.1 ∈ used → ∃ j : Fin m, j.1 < k ∧ parkCar? f j = some x) := by
  intro k hk
  induction k with
  | zero =>
    refine ⟨[], rfl, rfl, List.nodup_nil, fun _ h ↦ (by cases h),
      fun j hj ↦ (by omega), fun _ h ↦ (by cases h)⟩
  | succ k ih =>
    have hkm : k < m := by omega
    obtain ⟨used, hpref, hlen, hnodup, hlt, hcars, hused_mem⟩ := ih (by omega)
    have hsome : ∃ p : Fin m, firstFreeSpot m used (f ⟨k, hkm⟩).1 = some p := by
      cases hsp : firstFreeSpot m used (f ⟨k, hkm⟩).1 with
      | some p => exact ⟨p, rfl⟩
      | none =>
        exfalso
        have hall := firstFreeSpot_spec used (f ⟨k, hkm⟩)
        rw [hsp] at hall
        have hB_nonempty : ∃ b : Fin m, b.1 ∉ used := by
          by_contra hall_in
          push Not at hall_in
          have hsub : (Finset.univ : Finset (Fin m)) ⊆ used.toFinset.attach.image
              (fun x ↦ ⟨x.1, hlt x.1 (List.mem_toFinset.mp x.2)⟩) := by
            intro x _
            rw [Finset.mem_image]
            exact ⟨⟨x.1, List.mem_toFinset.mpr (hall_in x)⟩, Finset.mem_attach _ _, Fin.ext rfl⟩
          have h1 : m ≤ used.toFinset.card := by
            calc m = (Finset.univ : Finset (Fin m)).card := (Finset.card_fin m).symm
              _ ≤ _ := Finset.card_le_card hsub
              _ ≤ used.toFinset.attach.card := Finset.card_image_le
              _ = used.toFinset.card := Finset.card_attach
          have h2 : used.toFinset.card ≤ used.length := List.toFinset_card_le used
          omega
        let freeSet : Finset (Fin m) := Finset.univ.filter fun s : Fin m ↦ s.1 ∉ used
        have hfree_ne : freeSet.Nonempty := by
          obtain ⟨b, hb⟩ := hB_nonempty
          exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩
        let b₀ : Fin m := freeSet.max' hfree_ne
        have hb₀_free : b₀.1 ∉ used := (Finset.mem_filter.mp (Finset.max'_mem freeSet hfree_ne)).2
        have hb₀_lt : b₀ < f ⟨k, hkm⟩ := by
          by_contra hge
          exact hb₀_free (hall b₀ (not_lt.mp hge))
        have hgt_used : ∀ s : Fin m, b₀ < s → s.1 ∈ used := by
          intro s hs
          by_contra hnf
          have hmem : s ∈ freeSet := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnf⟩
          exact not_le_of_gt hs (Finset.le_max' freeSet s hmem)
        have hcar_lt : ∀ j : Fin m, j.1 < k → f j ≤ b₀ →
            ∀ p : Fin m, parkCar? f j = some p → p < b₀ := by
          intro j hjk hfj p hp
          simp only [parkCar?] at hp
          cases hpj : parkPrefix? f j.1 with
          | none => simp [hpj] at hp
          | some uj =>
            simp only [hpj] at hp
            have hspecj := firstFreeSpot_spec uj (f j)
            rw [hp] at hspecj
            by_contra hge
            have hle : b₀ ≤ p := not_lt.mp hge
            rcases eq_or_lt_of_le hle with rfl | hltp
            · obtain ⟨p', hp', hmem'⟩ := hcars j hjk
              simp only [parkCar?, hpj] at hp'
              rw [hp] at hp'; cases hp'
              exact hb₀_free hmem'
            · have hb₀_in_uj : b₀.1 ∈ uj := hspecj.2.2 b₀ hfj hltp
              exact hb₀_free (parkPrefix?_sublist f (by omega) hpj hpref b₀.1 hb₀_in_uj)
        have hcard_all : b₀.1 + 1 ≤ (Finset.univ.filter fun i : Fin m ↦ (f i).1 ≤ b₀.1).card :=
          hf b₀
        let S_lt := Finset.univ.filter fun i : Fin m ↦ i.1 < k ∧ (f i).1 ≤ b₀.1
        let S_gt := Finset.univ.filter fun i : Fin m ↦ k < i.1
        have hsub_S : (Finset.univ.filter fun i : Fin m ↦ (f i).1 ≤ b₀.1) ⊆ S_lt ∪ S_gt := by
          intro i hi
          have hfi : (f i).1 ≤ b₀.1 := (Finset.mem_filter.mp hi).2
          rw [Finset.mem_union]
          rcases lt_trichotomy i.1 k with hlt' | heq' | hgt'
          · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt', hfi⟩)
          · exfalso
            have hik : i = ⟨k, hkm⟩ := Fin.ext heq'
            rw [hik] at hfi
            exact not_lt_of_ge hfi hb₀_lt
          · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt'⟩)
        have hS_gt_card : S_gt.card = m - 1 - k := by
          have hbij : S_gt.card = (Finset.Ioo k m).card := by
            refine Finset.card_bij (fun i _ ↦ i.1) (fun i hi ↦ ?_)
              (fun _ _ _ _ h ↦ Fin.ext h) (fun x hx ↦ ?_)
            · rw [Finset.mem_Ioo]; exact ⟨(Finset.mem_filter.mp hi).2, i.isLt⟩
            · rw [Finset.mem_Ioo] at hx
              exact ⟨⟨x, hx.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx.1⟩, rfl⟩
          rw [hbij, Nat.card_Ioo]; omega
        let U_lt := used.toFinset.filter (· < b₀.1)
        let U_gt := used.toFinset.filter (b₀.1 < ·)
        have hcar_inj : ∀ j₁ j₂ : Fin m, j₁.1 < k → j₂.1 < k → ∀ p : Fin m,
            parkCar? f j₁ = some p → parkCar? f j₂ = some p → j₁ = j₂ := by
          intro j₁ j₂ hj₁ hj₂ p hp₁ hp₂
          wlog hlt12 : j₁ < j₂ generalizing j₁ j₂
          · rcases eq_or_lt_of_le (not_lt.mp hlt12) with rfl | hgt12
            · rfl
            · exact (this j₂ j₁ hj₂ hj₁ hp₂ hp₁ hgt12).symm
          exfalso
          simp only [parkCar?] at hp₁ hp₂
          cases h1 : parkPrefix? f j₁.1 with
          | none => simp [h1] at hp₁
          | some u1 =>
            simp only [h1] at hp₁
            cases h2 : parkPrefix? f j₂.1 with
            | none => simp [h2] at hp₂
            | some u2 =>
              simp only [h2] at hp₂
              have h1succ : parkPrefix? f (j₁.1 + 1) = some (p.1 :: u1) := by
                simp only [parkPrefix?, j₁.isLt, ↓reduceDIte, h1, hp₁]
              have hp_in_u2 : p.1 ∈ u2 :=
                parkPrefix?_sublist f hlt12 h1succ h2 p.1 List.mem_cons_self
              have hspec2 := firstFreeSpot_spec u2 (f j₂)
              rw [hp₂] at hspec2
              exact hspec2.2.1 hp_in_u2
        have hS_lt_card : S_lt.card ≤ U_lt.card := by
          have hex_fn : ∀ i ∈ S_lt, ∃ p : Fin m, parkCar? f i = some p ∧ p.1 ∈ U_lt := by
            intro i hi
            have hi' := (Finset.mem_filter.mp hi).2
            obtain ⟨p, hp, hpmem⟩ := hcars i hi'.1
            refine ⟨p, hp, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hpmem, ?_⟩⟩
            exact hcar_lt i hi'.1 hi'.2 p hp
          let g : Fin m → ℕ := fun i ↦ (parkCar? f i).elim 0 (·.1)
          refine Finset.card_le_card_of_injOn g (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ heq ↦ ?_)
          · obtain ⟨p, hp, hpmem⟩ := hex_fn i hi
            simpa [g, hp] using hpmem
          · obtain ⟨p₁, hp₁, _⟩ := hex_fn i₁ hi₁
            obtain ⟨p₂, hp₂, _⟩ := hex_fn i₂ hi₂
            have hp_eq : p₁ = p₂ := Fin.ext (by simpa [g, hp₁, hp₂] using heq)
            subst hp_eq
            exact hcar_inj i₁ i₂ (Finset.mem_filter.mp hi₁).2.1
              (Finset.mem_filter.mp hi₂).2.1 p₁ hp₁ hp₂
        have hU_gt_card : m - 1 - b₀.1 ≤ U_gt.card := by
          have hsub' : Finset.Ioo b₀.1 m ⊆ U_gt := by
            intro x hx
            rw [Finset.mem_Ioo] at hx
            exact Finset.mem_filter.mpr
              ⟨List.mem_toFinset.mpr (hgt_used ⟨x, hx.2⟩ hx.1), hx.1⟩
          calc m - 1 - b₀.1 = (Finset.Ioo b₀.1 m).card := by rw [Nat.card_Ioo]; omega
            _ ≤ U_gt.card := Finset.card_le_card hsub'
        have hU_sum : U_lt.card + U_gt.card ≤ k := by
          have hdisj : Disjoint U_lt U_gt := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
            have := (Finset.mem_filter.mp h1).2
            have := (Finset.mem_filter.mp h2).2
            omega
          calc U_lt.card + U_gt.card = (U_lt ∪ U_gt).card :=
                (Finset.card_union_of_disjoint hdisj).symm
            _ ≤ used.toFinset.card := Finset.card_le_card (Finset.union_subset
                (Finset.filter_subset _ _) (Finset.filter_subset _ _))
            _ ≤ used.length := List.toFinset_card_le used
            _ = k := hlen
        have hcard_ub : (Finset.univ.filter fun i : Fin m ↦ (f i).1 ≤ b₀.1).card ≤
            S_lt.card + S_gt.card :=
          (Finset.card_le_card hsub_S).trans (Finset.card_union_le S_lt S_gt)
        omega
    obtain ⟨p, hp⟩ := hsome
    have hspec := firstFreeSpot_spec used (f ⟨k, hkm⟩)
    rw [hp] at hspec
    refine ⟨p.1 :: used, ?_, by simp [hlen], List.nodup_cons.mpr ⟨hspec.2.1, hnodup⟩,
      fun x hx ↦ ?_, fun j hj ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [parkPrefix?, hkm, ↓reduceDIte, hpref, hp]
    · rcases List.mem_cons.mp hx with rfl | hx'
      · exact p.isLt
      · exact hlt x hx'
    · rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hjlt | hjeq
      · obtain ⟨q, hq, hqmem⟩ := hcars j hjlt
        exact ⟨q, hq, List.mem_cons_of_mem _ hqmem⟩
      · have hjk : j = ⟨k, hkm⟩ := Fin.ext hjeq
        subst hjk
        exact ⟨p, by simp [parkCar?, hpref, hp], List.mem_cons_self⟩
    · rcases List.mem_cons.mp hx with heq | hx'
      · have hxp : x = p := Fin.ext heq
        subst hxp
        exact ⟨⟨k, hkm⟩, Nat.lt_succ_self k, by simp [parkCar?, hpref, hp]⟩
      · obtain ⟨j, hjk, hj⟩ := hused_mem x hx'
        exact ⟨j, Nat.lt_succ_of_lt hjk, hj⟩

private theorem parkCar?_mem_prefix_iff {m : ℕ} {f : Fin m → Fin m} (hf : IsParkingFunction f)
    {k : ℕ} (hk : k ≤ m) {used : List ℕ} (hpref : parkPrefix? f k = some used) (s : Fin m) :
    s.1 ∈ used ↔ ∃ j : Fin m, j.1 < k ∧ parkCar? f j = some s := by
  obtain ⟨used', hpref', _, _, _, hcars, hused_mem⟩ := parkPrefix?_spec hf k hk
  rw [hpref] at hpref'; cases hpref'
  constructor
  · intro hs
    exact hused_mem s hs
  · rintro ⟨j, hjk, hj⟩
    obtain ⟨p, hp, hpmem⟩ := hcars j hjk
    rw [hj] at hp; cases hp
    exact hpmem

private theorem parkCar?_some_of_isParkingFunction {m : ℕ} {f : Fin m → Fin m}
    (hf : IsParkingFunction f) (i : Fin m) :
    ∃ p : Fin m, parkCar? f i = some p := by
  obtain ⟨_, _, _, _, _, hcars, _⟩ := parkPrefix?_spec hf m le_rfl
  obtain ⟨p, hp, _⟩ := hcars i i.isLt
  exact ⟨p, hp⟩

private noncomputable def parkCarFun {m : ℕ} {f : Fin m → Fin m} (hf : IsParkingFunction f)
    (i : Fin m) : Fin m :=
  (parkCar?_some_of_isParkingFunction hf i).choose

private theorem parkCar?_eq_some_parkCarFun {m : ℕ} {f : Fin m → Fin m}
    (hf : IsParkingFunction f) (i : Fin m) :
    parkCar? f i = some (parkCarFun hf i) :=
  (parkCar?_some_of_isParkingFunction hf i).choose_spec

private theorem parkCarFun_spec {m : ℕ} {f : Fin m → Fin m} (hf : IsParkingFunction f)
    (i : Fin m) :
    f i ≤ parkCarFun hf i ∧
      (∀ j : Fin m, j < i → parkCarFun hf j ≠ parkCarFun hf i) ∧
      (∀ t : Fin m, f i ≤ t → t < parkCarFun hf i →
        ∃ j : Fin m, j < i ∧ parkCarFun hf j = t) := by
  obtain ⟨ui, hpi, _, _, _, _, _⟩ := parkPrefix?_spec hf i.1 (by omega)
  have hp := parkCar?_eq_some_parkCarFun hf i
  simp only [parkCar?, hpi] at hp
  have hspec := firstFreeSpot_spec ui (f i)
  rw [hp] at hspec
  refine ⟨hspec.1, fun j hji heq ↦ ?_, fun t hft htp ↦ ?_⟩
  · have hmem : (parkCarFun hf j).1 ∈ ui :=
      (parkCar?_mem_prefix_iff hf (by omega) hpi (parkCarFun hf j)).mpr
        ⟨j, hji, parkCar?_eq_some_parkCarFun hf j⟩
    rw [heq] at hmem
    exact hspec.2.1 hmem
  · have htmem : t.1 ∈ ui := hspec.2.2 t hft htp
    obtain ⟨j, hji, hj⟩ := (parkCar?_mem_prefix_iff hf (by omega) hpi t).mp htmem
    have hjeq : parkCarFun hf j = t := by
      have h1 := parkCar?_eq_some_parkCarFun hf j
      rw [hj] at h1; cases h1; rfl
    exact ⟨j, hji, hjeq⟩

private theorem parkCarFun_injective {m : ℕ} {f : Fin m → Fin m} (hf : IsParkingFunction f) :
    Function.Injective (parkCarFun hf) := by
  intro i₁ i₂ heq
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · exact absurd heq ((parkCarFun_spec hf i₂).2.1 i₁ hlt)
  · rfl
  · exact absurd heq.symm ((parkCarFun_spec hf i₁).2.1 i₂ hgt)

/-- The parking outcome permutation of a parking function `f`. -/
noncomputable def parkingOutcome {m : ℕ} {f : Fin m → Fin m}
    (hf : IsParkingFunction f) : Equiv.Perm (Fin m) :=
  Equiv.ofBijective (parkCarFun hf) ((Finite.injective_iff_bijective).mp (parkCarFun_injective hf))

/-- Computable `parkCar?` agrees with `parkingOutcome`. -/
theorem parkCar?_eq_some_parkingOutcome {m : ℕ} {f : Fin m → Fin m}
    (hf : IsParkingFunction f) (i : Fin m) :
    parkCar? f i = some (parkingOutcome hf i) :=
  parkCar?_eq_some_parkCarFun hf i

/-- Every car parks at or after its preferred spot. -/
theorem le_parkingOutcome {m : ℕ} {f : Fin m → Fin m} (hf : IsParkingFunction f) (i : Fin m) :
    f i ≤ parkingOutcome hf i :=
  (parkCarFun_spec hf i).1

/-- Car `i` parks at the least available spot `≥ f i`. -/
theorem isLeast_parkingOutcome {m : ℕ} {f : Fin m → Fin m} (hf : IsParkingFunction f) (i : Fin m) :
    IsLeast {s : Fin m | f i ≤ s ∧ ∀ j : Fin m, j < i → parkingOutcome hf j ≠ s}
      (parkingOutcome hf i) := by
  refine ⟨⟨le_parkingOutcome hf i, (parkCarFun_spec hf i).2.1⟩, fun s ⟨hfs, hfree⟩ ↦ ?_⟩
  by_contra hlt
  obtain ⟨j, hji, hj⟩ := (parkCarFun_spec hf i).2.2 s hfs (not_le.mp hlt)
  exact hfree j hji hj

/-- Every spot `s` strictly between `f i` and `parkingOutcome hf i` was taken by an earlier car. -/
theorem parkingOutcome_symm_lt_of_lt {m : ℕ} {f : Fin m → Fin m} (hf : IsParkingFunction f)
    {i s : Fin m} (his : f i ≤ s) (hs : s < parkingOutcome hf i) :
    (parkingOutcome hf).symm s < i := by
  obtain ⟨j, hji, hj⟩ := (parkCarFun_spec hf i).2.2 s his hs
  have hsymm : (parkingOutcome hf).symm s = j := by
    apply (parkingOutcome hf).injective
    rw [(parkingOutcome hf).apply_symm_apply]
    exact hj.symm
  rwa [hsymm]

/-- Characterization of the parking outcome permutation. -/
theorem parkingOutcome_eq_iff {m : ℕ} {f : Fin m → Fin m} (hf : IsParkingFunction f)
    (σ : Equiv.Perm (Fin m)) :
    parkingOutcome hf = σ ↔
      (∀ i : Fin m, f i ≤ σ i) ∧
        (∀ i s : Fin m, f i ≤ s → s < σ i → σ.symm s < i) := by
  constructor
  · rintro rfl
    exact ⟨le_parkingOutcome hf, fun _ _ his hs ↦ parkingOutcome_symm_lt_of_lt hf his hs⟩
  · rintro ⟨hle, hlt⟩
    refine Equiv.ext fun i ↦ ?_
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      apply le_antisymm
      · refine (isLeast_parkingOutcome hf i).2 ⟨hle i, fun j hji heq ↦ ?_⟩
        rw [ih j hji] at heq
        exact hji.ne (σ.injective heq)
      · by_contra hgt
        have hsymm_lt : σ.symm (parkingOutcome hf i) < i :=
          hlt i (parkingOutcome hf i) (le_parkingOutcome hf i) (not_le.mp hgt)
        have hprev := ih (σ.symm (parkingOutcome hf i)) hsymm_lt
        rw [σ.apply_symm_apply] at hprev
        exact hsymm_lt.ne ((parkingOutcome hf).injective hprev)

/-- The first car (car `0`) always parks in its preferred spot `f 0`. -/
theorem parkingOutcome_zero {m : ℕ} {f : Fin m → Fin m} (hf : IsParkingFunction f) (hm : 0 < m) :
    parkingOutcome hf ⟨0, hm⟩ = f ⟨0, hm⟩ := by
  apply le_antisymm
  · exact (isLeast_parkingOutcome hf ⟨0, hm⟩).2 ⟨le_rfl, fun j hj ↦ by
      have : j.1 < 0 := hj; omega⟩
  · exact le_parkingOutcome hf ⟨0, hm⟩

/-- If every car `i` prefers a spot `f i ≤ i`, then the parking outcome is the identity. -/
theorem parkingOutcome_eq_refl_of_le {m : ℕ} {f : Fin m → Fin m} (hf : IsParkingFunction f)
    (h : ∀ i : Fin m, f i ≤ i) :
    parkingOutcome hf = Equiv.refl (Fin m) := by
  rw [parkingOutcome_eq_iff]
  exact ⟨h, fun _ _ _ hs ↦ hs⟩

/-- The displacement of car `i` under parking function `f`. -/
@[expose] noncomputable def carDisplacement {m : ℕ} {f : Fin m → Fin m}
    (hf : IsParkingFunction f) (i : Fin m) : ℕ :=
  (parkingOutcome hf i).1 - (f i).1

/-- Definitional unfolding of `carDisplacement`. -/
theorem carDisplacement_def {m : ℕ} {f : Fin m → Fin m} (hf : IsParkingFunction f) (i : Fin m) :
    carDisplacement hf i = (parkingOutcome hf i).1 - (f i).1 :=
  rfl

/-- The total displacement of a parking function `f`. -/
@[expose] noncomputable def totalDisplacement {m : ℕ} {f : Fin m → Fin m}
    (hf : IsParkingFunction f) : ℕ :=
  ∑ i : Fin m, carDisplacement hf i

/-- Definitional unfolding of `totalDisplacement`. -/
theorem totalDisplacement_def {m : ℕ} {f : Fin m → Fin m} (hf : IsParkingFunction f) :
    totalDisplacement hf = ∑ i : Fin m, carDisplacement hf i :=
  rfl

private theorem totalDisplacement_add_sum {m : ℕ} {f : Fin m → Fin m} (hf : IsParkingFunction f) :
    totalDisplacement hf + ∑ i : Fin m, (f i).1 = ∑ i : Fin m, i.1 := by
  rw [totalDisplacement_def, ← Finset.sum_add_distrib]
  have hterm : ∀ i : Fin m, carDisplacement hf i + (f i).1 = (parkingOutcome hf i).1 := fun i ↦
    Nat.sub_add_cancel (Fin.le_def.mp (le_parkingOutcome hf i))
  simp_rw [hterm]
  exact Equiv.sum_comp (parkingOutcome hf) (fun i : Fin m ↦ i.1)

/-- Total displacement is invariant under permuting cars. -/
theorem totalDisplacement_comp_equiv {m : ℕ} {f : Fin m → Fin m} (hf : IsParkingFunction f)
    (σ : Equiv.Perm (Fin m)) :
    totalDisplacement ((isParkingFunction_comp_equiv f σ).mpr hf) = totalDisplacement hf := by
  have h1 := totalDisplacement_add_sum ((isParkingFunction_comp_equiv f σ).mpr hf)
  have h2 := totalDisplacement_add_sum hf
  have hsum : (∑ i : Fin m, (f (σ i)).1) = ∑ i : Fin m, (f i).1 :=
    Equiv.sum_comp σ (fun i : Fin m ↦ (f i).1)
  change totalDisplacement ((isParkingFunction_comp_equiv f σ).mpr hf) +
      ∑ i : Fin m, (f (σ i)).1 = ∑ i : Fin m, i.1 at h1
  omega

/-- Car `i` is *lucky* if it parks in its preferred spot `f i`. -/
@[expose] def IsLuckyCar {m : ℕ} {f : Fin m → Fin m} (hf : IsParkingFunction f)
    (i : Fin m) : Prop :=
  parkingOutcome hf i = f i

/-- Decidability of `IsLuckyCar`. -/
noncomputable instance instDecidableIsLuckyCar {m : ℕ} {f : Fin m → Fin m}
    (hf : IsParkingFunction f) (i : Fin m) : Decidable (IsLuckyCar hf i) :=
  inferInstanceAs (Decidable (parkingOutcome hf i = f i))

/-- Characterization of `IsLuckyCar` via `parkingOutcome`. -/
theorem isLuckyCar_iff_parkingOutcome_eq {m : ℕ} {f : Fin m → Fin m}
    (hf : IsParkingFunction f) (i : Fin m) :
    IsLuckyCar hf i ↔ parkingOutcome hf i = f i :=
  Iff.rfl

/-- Car `i` is lucky if and only if its displacement is `0`. -/
theorem isLuckyCar_iff {m : ℕ} {f : Fin m → Fin m} (hf : IsParkingFunction f) (i : Fin m) :
    IsLuckyCar hf i ↔ carDisplacement hf i = 0 := by
  rw [isLuckyCar_iff_parkingOutcome_eq, carDisplacement_def, Fin.ext_iff]
  have hle : (f i).1 ≤ (parkingOutcome hf i).1 := le_parkingOutcome hf i
  omega

/-- Car `0` is always lucky when `0 < m`. -/
theorem isLuckyCar_zero {m : ℕ} {f : Fin m → Fin m} (hf : IsParkingFunction f) (hm : 0 < m) :
    IsLuckyCar hf ⟨0, hm⟩ := by
  rw [isLuckyCar_iff_parkingOutcome_eq]
  apply le_antisymm
  · exact (isLeast_parkingOutcome hf ⟨0, hm⟩).2 ⟨le_rfl, fun j hj ↦ by
      have : j.1 < 0 := hj; omega⟩
  · exact le_parkingOutcome hf ⟨0, hm⟩

/-! ### Stirling Permutations -/

/-- Predicate asserting that `f : Fin (2 * n) → Fin n` is a Stirling permutation of order `n`. -/
@[expose] def IsStirlingPermutation {n : ℕ} (f : Fin (2 * n) → Fin n) : Prop :=
  (∀ v : Fin n, (Finset.univ.filter fun i : Fin (2 * n) ↦ f i = v).card = 2) ∧
    (∀ i₁ i₂ i₃ : Fin (2 * n), i₁ < i₂ → i₂ < i₃ → f i₁ = f i₃ → f i₁ < f i₂)

instance {n : ℕ} (f : Fin (2 * n) → Fin n) : Decidable (IsStirlingPermutation f) :=
  inferInstanceAs (Decidable
    ((∀ v : Fin n, (Finset.univ.filter fun i : Fin (2 * n) ↦ f i = v).card = 2) ∧
      (∀ i₁ i₂ i₃ : Fin (2 * n), i₁ < i₂ → i₂ < i₃ → f i₁ = f i₃ → f i₁ < f i₂)))

/-- Characterization of `IsStirlingPermutation`. -/
theorem isStirlingPermutation_iff {n : ℕ} {f : Fin (2 * n) → Fin n} :
    IsStirlingPermutation f ↔
      (∀ v : Fin n, (Finset.univ.filter fun i : Fin (2 * n) ↦ f i = v).card = 2) ∧
        (∀ i₁ i₂ i₃ : Fin (2 * n), i₁ < i₂ → i₂ < i₃ → f i₁ = f i₃ → f i₁ < f i₂) :=
  Iff.rfl

/-- A Stirling permutation of order `n`: a word `Fin (2 * n) → Fin n` in which each letter occurs
twice and all entries between the two copies of `v` are strictly greater than `v`. -/
@[ext]
structure StirlingPermutation (n : ℕ) where
  /-- Underlying word `Fin (2 * n) → Fin n`. -/
  toFun : Fin (2 * n) → Fin n
  /-- Each letter `v : Fin n` occurs exactly twice. -/
  count_eq_two' : ∀ v : Fin n, (Finset.univ.filter fun i : Fin (2 * n) ↦ toFun i = v).card = 2
  /-- Entries between the two occurrences of a value are strictly larger. -/
  stirling' : ∀ i₁ i₂ i₃ : Fin (2 * n),
    i₁ < i₂ → i₂ < i₃ → toFun i₁ = toFun i₃ → toFun i₁ < toFun i₂

namespace StirlingPermutation

instance {n : ℕ} : CoeFun (StirlingPermutation n) (fun _ ↦ Fin (2 * n) → Fin n) where
  coe := StirlingPermutation.toFun

instance {n : ℕ} : DecidableEq (StirlingPermutation n) := fun w₁ w₂ ↦
  decidable_of_iff (w₁.toFun = w₂.toFun)
    ⟨StirlingPermutation.ext, congrArg StirlingPermutation.toFun⟩

instance {n : ℕ} : Fintype (StirlingPermutation n) :=
  Fintype.ofEquiv { f : Fin (2 * n) → Fin n // IsStirlingPermutation f }
    { toFun := fun ⟨f, h1, h2⟩ ↦ ⟨f, h1, h2⟩
      invFun := fun w ↦ ⟨w.toFun, w.count_eq_two', w.stirling'⟩
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨_, _, _⟩ ↦ rfl }

/-- Pointwise extensionality for Stirling permutations. -/
theorem ext_iff_apply {n : ℕ} {w₁ w₂ : StirlingPermutation n} :
    w₁ = w₂ ↔ ∀ i : Fin (2 * n), w₁ i = w₂ i :=
  ⟨fun h i ↦ congrArg (fun w : StirlingPermutation n ↦ w i) h,
    fun h ↦ StirlingPermutation.ext (funext h)⟩

/-- Each letter `v : Fin n` appears twice in `w`. -/
theorem count_eq_two {n : ℕ} (w : StirlingPermutation n) (v : Fin n) :
    (Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v).card = 2 :=
  w.count_eq_two' v

/-- The Stirling condition on `w`. -/
theorem stirling {n : ℕ} (w : StirlingPermutation n) {i₁ i₂ i₃ : Fin (2 * n)}
    (h₁₂ : i₁ < i₂) (h₂₃ : i₂ < i₃) (h₁₃ : w i₁ = w i₃) : w i₁ < w i₂ :=
  w.stirling' i₁ i₂ i₃ h₁₂ h₂₃ h₁₃

/-- The underlying function of `w` satisfies `IsStirlingPermutation`. -/
theorem isStirlingPermutation {n : ℕ} (w : StirlingPermutation n) :
    IsStirlingPermutation (w : Fin (2 * n) → Fin n) :=
  ⟨w.count_eq_two', w.stirling'⟩

/-- The first occurrence position of letter `v` in `w`. -/
@[expose] def firstPos {n : ℕ} (w : StirlingPermutation n) (v : Fin n) : Fin (2 * n) :=
  (Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v).min'
    (Finset.card_pos.mp (by rw [w.count_eq_two v]; omega))

/-- The second occurrence position of letter `v` in `w`. -/
@[expose] def secondPos {n : ℕ} (w : StirlingPermutation n) (v : Fin n) : Fin (2 * n) :=
  (Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v).max'
    (Finset.card_pos.mp (by rw [w.count_eq_two v]; omega))

/-- Value of `w` at `w.firstPos v`. -/
@[simp] theorem apply_firstPos {n : ℕ} (w : StirlingPermutation n) (v : Fin n) :
    w (w.firstPos v) = v :=
  (Finset.mem_filter.mp
    (Finset.min'_mem (Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v) _)).2

/-- Value of `w` at `w.secondPos v`. -/
@[simp] theorem apply_secondPos {n : ℕ} (w : StirlingPermutation n) (v : Fin n) :
    w (w.secondPos v) = v :=
  (Finset.mem_filter.mp
    (Finset.max'_mem (Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v) _)).2

/-- `w.firstPos v` is at most any position where `w i = v`. -/
theorem firstPos_le_of_eq {n : ℕ} (w : StirlingPermutation n) {i : Fin (2 * n)} {v : Fin n}
    (h : w i = v) : w.firstPos v ≤ i :=
  Finset.min'_le _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- Any position where `w i = v` is at most `w.secondPos v`. -/
theorem le_secondPos_of_eq {n : ℕ} (w : StirlingPermutation n) {i : Fin (2 * n)} {v : Fin n}
    (h : w i = v) : i ≤ w.secondPos v :=
  Finset.le_max' _ i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- The first occurrence of `v` strictly precedes the second occurrence of `v`. -/
theorem firstPos_lt_secondPos {n : ℕ} (w : StirlingPermutation n) (v : Fin n) :
    w.firstPos v < w.secondPos v := by
  have hle : w.firstPos v ≤ w.secondPos v := w.firstPos_le_of_eq (w.apply_secondPos v)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have hsub : (Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v) ⊆ {w.firstPos v} := by
    intro i hi
    rw [Finset.mem_singleton]
    have h1 : w.firstPos v ≤ i := w.firstPos_le_of_eq (Finset.mem_filter.mp hi).2
    have h2 : i ≤ w.secondPos v := w.le_secondPos_of_eq (Finset.mem_filter.mp hi).2
    rw [← heq] at h2
    exact le_antisymm h2 h1
  have hcard := Finset.card_le_card hsub
  rw [w.count_eq_two v, Finset.card_singleton] at hcard
  omega

/-- Every position where `w i = v` is either `w.firstPos v` or `w.secondPos v`. -/
theorem eq_firstPos_or_secondPos {n : ℕ} (w : StirlingPermutation n) {i : Fin (2 * n)} {v : Fin n}
    (h : w i = v) : i = w.firstPos v ∨ i = w.secondPos v := by
  have hpair : ({w.firstPos v, w.secondPos v} : Finset (Fin (2 * n))) =
      Finset.univ.filter fun j : Fin (2 * n) ↦ w j = v := by
    apply Finset.eq_of_subset_of_card_le
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.apply_firstPos v⟩
      · rw [Finset.mem_singleton.mp hj']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.apply_secondPos v⟩
    · rw [w.count_eq_two v, Finset.card_pair (w.firstPos_lt_secondPos v).ne]
  have hi : i ∈ ({w.firstPos v, w.secondPos v} : Finset (Fin (2 * n))) := by
    rw [hpair]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
  simpa only [Finset.mem_insert, Finset.mem_singleton] using hi

/-- Every entry strictly between `w.firstPos v` and `w.secondPos v` is strictly greater than `v`. -/
theorem lt_of_firstPos_lt_lt_secondPos {n : ℕ} (w : StirlingPermutation n) {v : Fin n}
    {j : Fin (2 * n)} (h₁ : w.firstPos v < j) (h₂ : j < w.secondPos v) : v < w j := by
  have h := w.stirling h₁ h₂ ((w.apply_firstPos v).trans (w.apply_secondPos v).symm)
  rwa [w.apply_firstPos] at h

/-- `w.firstPos` is injective. -/
theorem firstPos_injective {n : ℕ} (w : StirlingPermutation n) : Function.Injective w.firstPos := by
  intro v₁ v₂ heq
  have := congrArg w heq
  simpa only [apply_firstPos] using this

/-- `w.secondPos` is injective. -/
theorem secondPos_injective {n : ℕ} (w : StirlingPermutation n) :
    Function.Injective w.secondPos := by
  intro v₁ v₂ heq
  have := congrArg w heq
  simpa only [apply_secondPos] using this

/-- Position `i` is the first occurrence of its value `w i`. -/
@[expose] def IsFirstOcc {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) : Prop :=
  i = w.firstPos (w i)

/-- Decidability of `IsFirstOcc`. -/
instance instDecidableIsFirstOcc {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    Decidable (w.IsFirstOcc i) :=
  inferInstanceAs (Decidable (i = w.firstPos (w i)))

/-- Position `i` is the second occurrence of its value `w i`. -/
@[expose] def IsSecondOcc {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) : Prop :=
  i = w.secondPos (w i)

/-- Decidability of `IsSecondOcc`. -/
instance instDecidableIsSecondOcc {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    Decidable (w.IsSecondOcc i) :=
  inferInstanceAs (Decidable (i = w.secondPos (w i)))

/-- Characterization of `IsFirstOcc`. -/
theorem isFirstOcc_iff {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    w.IsFirstOcc i ↔ i = w.firstPos (w i) :=
  Iff.rfl

/-- Characterization of `IsSecondOcc`. -/
theorem isSecondOcc_iff {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    w.IsSecondOcc i ↔ i = w.secondPos (w i) :=
  Iff.rfl

/-- `w.firstPos v` is a first occurrence. -/
theorem isFirstOcc_firstPos {n : ℕ} (w : StirlingPermutation n) (v : Fin n) :
    w.IsFirstOcc (w.firstPos v) := by
  simp [isFirstOcc_iff]

/-- `w.secondPos v` is a second occurrence. -/
theorem isSecondOcc_secondPos {n : ℕ} (w : StirlingPermutation n) (v : Fin n) :
    w.IsSecondOcc (w.secondPos v) := by
  simp [isSecondOcc_iff]

/-- Position `i` is not a first occurrence iff it is a second occurrence. -/
theorem not_isFirstOcc_iff {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    ¬ w.IsFirstOcc i ↔ w.IsSecondOcc i := by
  rw [isFirstOcc_iff, isSecondOcc_iff]
  constructor
  · intro h
    rcases w.eq_firstPos_or_secondPos (i := i) (v := w i) rfl with h1 | h2
    · exact absurd h1 h
    · exact h2
  · intro h2 h1
    exact (w.firstPos_lt_secondPos (w i)).ne (h1.symm.trans h2)

/-- `i` is a first occurrence iff `i ≤ j` for all `j` with `w j = w i`. -/
theorem isFirstOcc_iff_forall_le {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    w.IsFirstOcc i ↔ ∀ j : Fin (2 * n), w j = w i → i ≤ j := by
  rw [isFirstOcc_iff]
  constructor
  · rintro hi j hj
    rw [hi]
    exact w.firstPos_le_of_eq hj
  · intro h
    exact le_antisymm (h (w.firstPos (w i)) (w.apply_firstPos (w i))) (w.firstPos_le_of_eq rfl)

/-- `i` is a second occurrence iff `j ≤ i` for all `j` with `w j = w i`. -/
theorem isSecondOcc_iff_forall_le {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    w.IsSecondOcc i ↔ ∀ j : Fin (2 * n), w j = w i → j ≤ i := by
  rw [isSecondOcc_iff]
  constructor
  · rintro hi j hj
    rw [hi]
    exact w.le_secondPos_of_eq hj
  · intro h
    exact le_antisymm (w.le_secondPos_of_eq rfl) (h (w.secondPos (w i)) (w.apply_secondPos (w i)))

/-- Embed a Stirling permutation `w : StirlingPermutation n` as a preference vector
`Fin (2 * n) → Fin (2 * n)`. -/
@[expose] def toParking {n : ℕ} (w : StirlingPermutation n) : Fin (2 * n) → Fin (2 * n) :=
  fun i ↦ (w i).castLE (by omega)

/-- Pointwise evaluation of `toParking`. -/
theorem toParking_apply {n : ℕ} (w : StirlingPermutation n) (i : Fin (2 * n)) :
    w.toParking i = (w i).castLE (by omega) :=
  rfl

/-- Every Stirling permutation embeds into a parking function. -/
theorem isParkingFunction_toParking {n : ℕ} (w : StirlingPermutation n) :
    IsParkingFunction w.toParking := by
  intro k
  by_cases hkn : k.1 < n
  · have hcard : (Finset.univ.filter fun i : Fin (2 * n) ↦ (w.toParking i).1 ≤ k.1).card =
        2 * (k.1 + 1) := by
      have hbi : (Finset.univ.filter fun i : Fin (2 * n) ↦ (w.toParking i).1 ≤ k.1) =
          (Finset.univ.filter fun v : Fin n ↦ v.1 ≤ k.1).biUnion
            (fun v ↦ Finset.univ.filter fun i : Fin (2 * n) ↦ w i = v) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
        simp only [toParking_apply, Fin.val_castLE]
        exact ⟨fun h ↦ ⟨w i, h, rfl⟩, fun ⟨v, hv, hwi⟩ ↦ hwi ▸ hv⟩
      rw [hbi, Finset.card_biUnion]
      · simp_rw [w.count_eq_two]
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
        congr 1
        have hbij : (Finset.univ.filter fun v : Fin n ↦ v.1 ≤ k.1).card =
            (Finset.range (k.1 + 1)).card :=
          Finset.card_bij (fun v _ ↦ v.1)
            (fun v hv ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hv).2))
            (fun _ _ _ _ h ↦ Fin.ext h)
            (fun x hx ↦ ⟨⟨x, by have := Finset.mem_range.mp hx; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                change x ≤ k.1; have := Finset.mem_range.mp hx; omega⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      · intro v₁ _ v₂ _ hne
        exact Finset.disjoint_left.mpr fun i h1 h2 ↦
          hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    omega
  · have hall :
        (Finset.univ.filter fun i : Fin (2 * n) ↦ (w.toParking i).1 ≤ k.1) = Finset.univ := by
      ext i
      rw [Finset.mem_filter]
      refine ⟨fun h ↦ h.1, fun _ ↦ ⟨Finset.mem_univ _, ?_⟩⟩
      simp only [toParking_apply, Fin.val_castLE]
      have := (w i).isLt
      omega
    rw [hall, Finset.card_univ, Fintype.card_fin]
    have := k.isLt
    omega

/-- Insert two adjacent copies of `Fin.last m` at gap `k : Fin (2 * m + 1)`. -/
@[expose] def insertPairFun {m : ℕ} (w : StirlingPermutation m) (k : Fin (2 * m + 1))
    (i : Fin (2 * (m + 1))) : Fin (m + 1) :=
  if h1 : i.1 < k.1 then (w ⟨i.1, by omega⟩).castSucc
  else if h2 : i.1 < k.1 + 2 then Fin.last m
  else (w ⟨i.1 - 2, by omega⟩).castSucc

/-- Insert two adjacent copies of `Fin.last m` at gap `k : Fin (2 * m + 1)` into a Stirling
permutation of order `m`. -/
@[expose] def insertPair {m : ℕ} (w : StirlingPermutation m) (k : Fin (2 * m + 1)) :
    StirlingPermutation (m + 1) where
  toFun := insertPairFun w k
  count_eq_two' v := by
    induction v using Fin.lastCases with
    | last =>
      have hfilt : (Finset.univ.filter fun i : Fin (2 * (m + 1)) ↦
          insertPairFun w k i = Fin.last m) =
          {⟨k.1, by omega⟩, ⟨k.1 + 1, by omega⟩} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, insertPairFun, Fin.ext_iff]
        split_ifs with h1 h2
        · simp only [Fin.val_castSucc, Fin.val_last]
          have := (w ⟨i.1, by omega⟩).isLt
          constructor <;> omega
        · simp only [Fin.val_last, true_iff]; omega
        · simp only [Fin.val_castSucc, Fin.val_last]
          have := (w ⟨i.1 - 2, by omega⟩).isLt
          constructor <;> omega
      rw [hfilt, Finset.card_pair]
      simp [Fin.ext_iff]
    | cast u =>
      refine Eq.trans (Finset.card_bij
        (fun (j : Fin (2 * m)) _ ↦
          if j.1 < k.1 then (⟨j.1, by omega⟩ : Fin (2 * (m + 1)))
          else ⟨j.1 + 2, by omega⟩)
        (fun j hj ↦ ?_) (fun j₁ _ j₂ _ heq ↦ ?_) (fun i hi ↦ ?_)).symm (w.count_eq_two u)
      · rw [Finset.mem_filter] at hj ⊢
        refine ⟨Finset.mem_univ _, ?_⟩
        dsimp only [insertPairFun]
        by_cases hjk : j.1 < k.1
        · simp only [hjk, ↓reduceIte, ↓reduceDIte]
          exact congrArg Fin.castSucc hj.2
        · have h1 : ¬ (j.1 + 2 < k.1) := by omega
          have h2 : ¬ (j.1 + 2 < k.1 + 2) := by omega
          simp only [hjk, ↓reduceIte, h1, h2, ↓reduceDIte]
          have hsub : (⟨j.1 + 2 - 2, by omega⟩ : Fin (2 * m)) = j :=
            Fin.ext (Nat.add_sub_cancel j.1 2)
          rw [hsub]
          exact congrArg Fin.castSucc hj.2
      · by_cases h1 : j₁.1 < k.1 <;> by_cases h2 : j₂.1 < k.1 <;>
          simp only [h1, h2, ↓reduceIte, Fin.ext_iff] at heq ⊢ <;> omega
      · have hval : insertPairFun w k i = u.castSucc := (Finset.mem_filter.mp hi).2
        dsimp only [insertPairFun] at hval
        split_ifs at hval with h1 h2
        · refine ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.castSucc_injective _ hval⟩, ?_⟩
          simp [h1]
        · exact absurd (congrArg Fin.val hval) (by simp; omega)
        · refine ⟨⟨i.1 - 2, by omega⟩, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, Fin.castSucc_injective _ hval⟩, ?_⟩
          have hnot : ¬ (i.1 - 2 < k.1) := by omega
          simp only [hnot, ↓reduceIte, Fin.ext_iff]
          omega
  stirling' i₁ i₂ i₃ h₁₂ h₂₃ h₁₃ := by
    have h12 : i₁.1 < i₂.1 := h₁₂
    have h23 : i₂.1 < i₃.1 := h₂₃
    dsimp only [insertPairFun] at h₁₃ ⊢
    by_cases h1a : i₁.1 < k.1
    · simp only [h1a, ↓reduceDIte] at h₁₃ ⊢
      by_cases h3a : i₃.1 < k.1
      · simp only [h3a, ↓reduceDIte] at h₁₃
        have h2a : i₂.1 < k.1 := by omega
        simp only [h2a, ↓reduceDIte]
        exact Fin.castSucc_lt_castSucc_iff.mpr
          (w.stirling (i₁ := ⟨i₁.1, by omega⟩) (i₂ := ⟨i₂.1, by omega⟩) (i₃ := ⟨i₃.1, by omega⟩)
            (Fin.mk_lt_mk.mpr h12) (Fin.mk_lt_mk.mpr h23) (Fin.castSucc_injective _ h₁₃))
      · simp only [h3a, ↓reduceDIte] at h₁₃
        by_cases h3b : i₃.1 < k.1 + 2
        · simp only [h3b, ↓reduceDIte] at h₁₃
          exact absurd h₁₃ (Fin.castSucc_lt_last _).ne
        · simp only [h3b, ↓reduceDIte] at h₁₃
          by_cases h2a : i₂.1 < k.1
          · simp only [h2a, ↓reduceDIte]
            exact Fin.castSucc_lt_castSucc_iff.mpr
              (w.stirling (i₁ := ⟨i₁.1, by omega⟩) (i₂ := ⟨i₂.1, by omega⟩)
                (i₃ := ⟨i₃.1 - 2, by omega⟩)
                (Fin.mk_lt_mk.mpr h12) (Fin.mk_lt_mk.mpr (by omega)) (Fin.castSucc_injective _ h₁₃))
          · by_cases h2b : i₂.1 < k.1 + 2
            · simp only [h2a, h2b, ↓reduceDIte]
              exact Fin.castSucc_lt_last _
            · simp only [h2a, h2b, ↓reduceDIte]
              exact Fin.castSucc_lt_castSucc_iff.mpr
                (w.stirling (i₁ := ⟨i₁.1, by omega⟩) (i₂ := ⟨i₂.1 - 2, by omega⟩)
                  (i₃ := ⟨i₃.1 - 2, by omega⟩)
                  (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
                  (Fin.castSucc_injective _ h₁₃))
    · simp only [h1a, ↓reduceDIte] at h₁₃ ⊢
      by_cases h1b : i₁.1 < k.1 + 2
      · simp only [h1b, ↓reduceDIte] at h₁₃
        have h3a : ¬ (i₃.1 < k.1) := by omega
        have h3b : ¬ (i₃.1 < k.1 + 2) := by omega
        simp only [h3a, h3b, ↓reduceDIte] at h₁₃
        exact absurd h₁₃.symm (Fin.castSucc_lt_last _).ne
      · simp only [h1b, ↓reduceDIte] at h₁₃ ⊢
        have h2a : ¬ (i₂.1 < k.1) := by omega
        have h2b : ¬ (i₂.1 < k.1 + 2) := by omega
        have h3a : ¬ (i₃.1 < k.1) := by omega
        have h3b : ¬ (i₃.1 < k.1 + 2) := by omega
        simp only [h2a, h2b, h3a, h3b, ↓reduceDIte] at h₁₃ ⊢
        exact Fin.castSucc_lt_castSucc_iff.mpr
          (w.stirling (i₁ := ⟨i₁.1 - 2, by omega⟩) (i₂ := ⟨i₂.1 - 2, by omega⟩)
            (i₃ := ⟨i₃.1 - 2, by omega⟩)
            (Fin.mk_lt_mk.mpr (by omega)) (Fin.mk_lt_mk.mpr (by omega))
            (Fin.castSucc_injective _ h₁₃))

/-- Value of `w.insertPair k` at positions strictly before `k`. -/
theorem insertPair_apply_lt {m : ℕ} (w : StirlingPermutation m) (k : Fin (2 * m + 1))
    {i : Fin (2 * (m + 1))} (hi : i.1 < k.1) :
    w.insertPair k i = (w ⟨i.1, by omega⟩).castSucc := by
  change insertPairFun w k i = _
  simp [insertPairFun, hi]

/-- Value of `w.insertPair k` at position `k`. -/
theorem insertPair_apply_fst {m : ℕ} (w : StirlingPermutation m) (k : Fin (2 * m + 1)) :
    w.insertPair k ⟨k.1, by omega⟩ = Fin.last m := by
  change insertPairFun w k ⟨k.1, by omega⟩ = _
  simp [insertPairFun]

/-- Value of `w.insertPair k` at position `k + 1`. -/
theorem insertPair_apply_snd {m : ℕ} (w : StirlingPermutation m) (k : Fin (2 * m + 1)) :
    w.insertPair k ⟨k.1 + 1, by omega⟩ = Fin.last m := by
  change insertPairFun w k ⟨k.1 + 1, by omega⟩ = _
  simp [insertPairFun]

/-- Value of `w.insertPair k` at positions `≥ k + 2`. -/
theorem insertPair_apply_ge {m : ℕ} (w : StirlingPermutation m) (k : Fin (2 * m + 1))
    {i : Fin (2 * (m + 1))} (hi : k.1 + 2 ≤ i.1) :
    w.insertPair k i = (w ⟨i.1 - 2, by omega⟩).castSucc := by
  change insertPairFun w k i = _
  have h1 : ¬ (i.1 < k.1) := by omega
  have h2 : ¬ (i.1 < k.1 + 2) := by omega
  simp [insertPairFun, h1, h2]

/-- The first occurrence of `Fin.last m` in `w.insertPair k` is at index `k`. -/
theorem firstPos_insertPair_last {m : ℕ} (w : StirlingPermutation m) (k : Fin (2 * m + 1)) :
    ((w.insertPair k).firstPos (Fin.last m)).1 = k.1 := by
  have hle : ((w.insertPair k).firstPos (Fin.last m)).1 ≤ k.1 :=
    (w.insertPair k).firstPos_le_of_eq (w.insertPair_apply_fst k)
  by_contra hne
  have hlt : ((w.insertPair k).firstPos (Fin.last m)).1 < k.1 := lt_of_le_of_ne hle hne
  have hval := w.insertPair_apply_lt k hlt
  rw [(w.insertPair k).apply_firstPos] at hval
  exact (Fin.castSucc_lt_last _).ne hval.symm

end StirlingPermutation

/-- Every Stirling permutation of order `n` has total displacement `n ^ 2`. -/
theorem totalDisplacement_toParking {n : ℕ} (w : StirlingPermutation n) :
    totalDisplacement w.isParkingFunction_toParking = n ^ 2 := by
  have hadd := totalDisplacement_add_sum w.isParkingFunction_toParking
  have hsum_w : (∑ i : Fin (2 * n), (w.toParking i).1) = 2 * ∑ v : Fin n, v.1 := by
    calc (∑ i : Fin (2 * n), (w.toParking i).1)
        = ∑ i : Fin (2 * n), (w i).1 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp [StirlingPermutation.toParking_apply]
      _ = ∑ v : Fin n, ∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n) ↦ w i = v), (w i).1 := by
          rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
      _ = ∑ v : Fin n, 2 * v.1 := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hcongr : (∑ i ∈ Finset.univ.filter (fun i : Fin (2 * n) ↦ w i = v), (w i).1) =
              ∑ _i ∈ Finset.univ.filter (fun i : Fin (2 * n) ↦ w i = v), v.1 :=
            Finset.sum_congr rfl fun i hi ↦ congrArg Fin.val (Finset.mem_filter.mp hi).2
          rw [hcongr, Finset.sum_const, w.count_eq_two v, smul_eq_mul]
      _ = 2 * ∑ v : Fin n, v.1 := (Finset.mul_sum _ _ _).symm
  have hsum_fin : ∀ k : ℕ, 2 * (∑ i : Fin k, i.1) = k * (k - 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Fin.sum_univ_castSucc, mul_add]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      cases k with
      | zero => simp
      | succ k =>
        simp only [Nat.add_sub_cancel]
        ring
  have h1 := hsum_fin (2 * n)
  have h2 := hsum_fin n
  cases n with
  | zero =>
    simp only [Nat.mul_zero, Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hadd
    exact hadd
  | succ n =>
    have hmul : 2 * totalDisplacement w.isParkingFunction_toParking + 2 * ((n + 1) * n) =
        2 * (n + 1) * (2 * n + 1) := by
      have h1' : 2 * ∑ i : Fin (2 * (n + 1)), i.1 = 2 * (n + 1) * (2 * n + 1) := by
        simpa [show 2 * (n + 1) - 1 = 2 * n + 1 by omega] using h1
      have h2' : 2 * ∑ v : Fin (n + 1), v.1 = (n + 1) * n := by
        simpa [Nat.add_sub_cancel] using h2
      omega
    have hdiff : 2 * (n + 1) * (2 * n + 1) = 2 * ((n + 1) ^ 2) + 2 * ((n + 1) * n) := by ring
    omega

/-- The canonical Stirling permutation `0, 0, 1, 1, ..., n - 1, n - 1` of order `n`. -/
@[expose] def canonStirling (n : ℕ) : StirlingPermutation n where
  toFun i := ⟨i.1 / 2, by omega⟩
  count_eq_two' v := by
    have hfilt : (Finset.univ.filter fun i : Fin (2 * n) ↦
        (⟨i.1 / 2, by omega⟩ : Fin n) = v) =
        {⟨2 * v.1, by omega⟩, ⟨2 * v.1 + 1, by omega⟩} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Fin.ext_iff]
      constructor <;> omega
    rw [hfilt, Finset.card_pair]
    simp [Fin.ext_iff]
  stirling' i₁ i₂ i₃ h₁₂ h₂₃ h₁₃ := by
    simp only [Fin.ext_iff, Fin.lt_def] at h₁₂ h₂₃ h₁₃ ⊢
    omega

private theorem secondPos_last_eq_firstPos_succ {m : ℕ} (z : StirlingPermutation (m + 1)) :
    (z.secondPos (Fin.last m)).1 = (z.firstPos (Fin.last m)).1 + 1 := by
  have hlt : (z.firstPos (Fin.last m)).1 < (z.secondPos (Fin.last m)).1 :=
    z.firstPos_lt_secondPos (Fin.last m)
  by_contra hne
  have hgap : (z.firstPos (Fin.last m)).1 + 1 < (z.secondPos (Fin.last m)).1 := by omega
  let mid : Fin (2 * (m + 1)) := ⟨(z.firstPos (Fin.last m)).1 + 1, by omega⟩
  have h1 : z.firstPos (Fin.last m) < mid := Fin.lt_def.mpr (by dsimp [mid]; omega)
  have h2 : mid < z.secondPos (Fin.last m) := Fin.lt_def.mpr hgap
  have hgt := z.lt_of_firstPos_lt_lt_secondPos (v := Fin.last m) (j := mid) h1 h2
  have hle : z mid ≤ Fin.last m := Fin.le_last _
  exact not_lt_of_ge hle hgt

private def removePairFun {m : ℕ} (z : StirlingPermutation (m + 1)) (j : Fin (2 * m)) : Fin m :=
  if hj : j.1 < (z.firstPos (Fin.last m)).1 then
    ⟨(z ⟨j.1, by omega⟩).1, by
      have hne : z ⟨j.1, by omega⟩ ≠ Fin.last m := by
        intro heq
        have : (z.firstPos (Fin.last m)).1 ≤ j.1 := z.firstPos_le_of_eq heq
        omega
      have hlt := (z ⟨j.1, by omega⟩).isLt
      have : (z ⟨j.1, by omega⟩).1 ≠ m := fun h ↦ hne (Fin.ext h)
      omega⟩
  else
    ⟨(z ⟨j.1 + 2, by omega⟩).1, by
      have hsec := secondPos_last_eq_firstPos_succ z
      have hne : z ⟨j.1 + 2, by omega⟩ ≠ Fin.last m := by
        intro heq
        have : j.1 + 2 ≤ (z.secondPos (Fin.last m)).1 := z.le_secondPos_of_eq heq
        omega
      have hlt := (z ⟨j.1 + 2, by omega⟩).isLt
      have : (z ⟨j.1 + 2, by omega⟩).1 ≠ m := fun h ↦ hne (Fin.ext h)
      omega⟩

private theorem removePairFun_val_lt {m : ℕ} (z : StirlingPermutation (m + 1)) (j : Fin (2 * m))
    (hj : j.1 < (z.firstPos (Fin.last m)).1) :
    (removePairFun z j).1 = (z ⟨j.1, by omega⟩).1 := by
  simp [removePairFun, hj]

private theorem removePairFun_val_ge {m : ℕ} (z : StirlingPermutation (m + 1)) (j : Fin (2 * m))
    (hj : ¬ j.1 < (z.firstPos (Fin.last m)).1) :
    (removePairFun z j).1 = (z ⟨j.1 + 2, by omega⟩).1 := by
  simp [removePairFun, hj]

private def removePair {m : ℕ} (z : StirlingPermutation (m + 1)) : StirlingPermutation m where
  toFun := removePairFun z
  count_eq_two' v := by
    have hsec := secondPos_last_eq_firstPos_succ z
    refine Eq.trans (Finset.card_bij
      (fun (j : Fin (2 * m)) _ ↦
        if j.1 < (z.firstPos (Fin.last m)).1 then (⟨j.1, by omega⟩ : Fin (2 * (m + 1)))
        else ⟨j.1 + 2, by omega⟩)
      (fun j hj ↦ ?_) (fun j₁ _ j₂ _ heq ↦ ?_) (fun i hi ↦ ?_)) (z.count_eq_two v.castSucc)
    · rw [Finset.mem_filter] at hj ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have hval := congrArg Fin.val hj.2
      by_cases h1 : j.1 < (z.firstPos (Fin.last m)).1
      · simp only [h1, ↓reduceIte]
        rw [removePairFun_val_lt z j h1] at hval
        exact Fin.ext hval
      · simp only [h1, ↓reduceIte]
        rw [removePairFun_val_ge z j h1] at hval
        exact Fin.ext hval
    · by_cases h1 : j₁.1 < (z.firstPos (Fin.last m)).1 <;>
        by_cases h2 : j₂.1 < (z.firstPos (Fin.last m)).1 <;>
        simp only [h1, h2, ↓reduceIte, Fin.ext_iff] at heq ⊢ <;> omega
    · have hvi : z i = v.castSucc := (Finset.mem_filter.mp hi).2
      have hne1 : i.1 ≠ (z.firstPos (Fin.last m)).1 := fun heq ↦ by
        have hi_eq : i = z.firstPos (Fin.last m) := Fin.ext heq
        rw [hi_eq, z.apply_firstPos] at hvi
        exact (Fin.castSucc_lt_last v).ne hvi.symm
      have hne2 : i.1 ≠ (z.firstPos (Fin.last m)).1 + 1 := fun heq ↦ by
        have hi_eq : i = z.secondPos (Fin.last m) := Fin.ext (heq.trans hsec.symm)
        rw [hi_eq, z.apply_secondPos] at hvi
        exact (Fin.castSucc_lt_last v).ne hvi.symm
      by_cases hik : i.1 < (z.firstPos (Fin.last m)).1
      · have hk_le : (z.firstPos (Fin.last m)).1 ≤ 2 * m := by
          have := (z.secondPos (Fin.last m)).isLt; omega
        refine ⟨⟨i.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · ext
          rw [removePairFun_val_lt z ⟨i.1, by omega⟩ hik]
          exact congrArg Fin.val hvi
        · simp [hik]
      · have hik2 : (z.firstPos (Fin.last m)).1 + 2 ≤ i.1 := by omega
        refine ⟨⟨i.1 - 2, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · have hnot : ¬ (i.1 - 2 < (z.firstPos (Fin.last m)).1) := by omega
          ext
          rw [removePairFun_val_ge z ⟨i.1 - 2, by omega⟩ hnot]
          have : i.1 - 2 + 2 = i.1 := by omega
          simpa [this] using congrArg Fin.val hvi
        · have hnot : ¬ (i.1 - 2 < (z.firstPos (Fin.last m)).1) := by omega
          simp only [hnot, ↓reduceIte, Fin.ext_iff]
          omega
  stirling' i₁ i₂ i₃ h₁₂ h₂₃ h₁₃ := by
    have h12 : i₁.1 < i₂.1 := h₁₂
    have h23 : i₂.1 < i₃.1 := h₂₃
    have hval := congrArg Fin.val h₁₃
    rw [Fin.lt_def]
    by_cases h1 : i₁.1 < (z.firstPos (Fin.last m)).1
    · rw [removePairFun_val_lt z i₁ h1] at hval ⊢
      by_cases h3 : i₃.1 < (z.firstPos (Fin.last m)).1
      · rw [removePairFun_val_lt z i₃ h3] at hval
        have h2 : i₂.1 < (z.firstPos (Fin.last m)).1 := by omega
        rw [removePairFun_val_lt z i₂ h2]
        exact z.stirling (i₁ := ⟨i₁.1, by omega⟩) (i₂ := ⟨i₂.1, by omega⟩)
          (i₃ := ⟨i₃.1, by omega⟩) (Fin.mk_lt_mk.mpr h12) (Fin.mk_lt_mk.mpr h23) (Fin.ext hval)
      · rw [removePairFun_val_ge z i₃ h3] at hval
        by_cases h2 : i₂.1 < (z.firstPos (Fin.last m)).1
        · rw [removePairFun_val_lt z i₂ h2]
          exact z.stirling (i₁ := ⟨i₁.1, by omega⟩) (i₂ := ⟨i₂.1, by omega⟩)
            (i₃ := ⟨i₃.1 + 2, by omega⟩) (Fin.mk_lt_mk.mpr h12)
            (Fin.mk_lt_mk.mpr (by omega)) (Fin.ext hval)
        · rw [removePairFun_val_ge z i₂ h2]
          exact z.stirling (i₁ := ⟨i₁.1, by omega⟩) (i₂ := ⟨i₂.1 + 2, by omega⟩)
            (i₃ := ⟨i₃.1 + 2, by omega⟩) (Fin.mk_lt_mk.mpr (by omega))
            (Fin.mk_lt_mk.mpr (by omega)) (Fin.ext hval)
    · have h2 : ¬ (i₂.1 < (z.firstPos (Fin.last m)).1) := by omega
      have h3 : ¬ (i₃.1 < (z.firstPos (Fin.last m)).1) := by omega
      rw [removePairFun_val_ge z i₁ h1, removePairFun_val_ge z i₃ h3] at hval
      rw [removePairFun_val_ge z i₁ h1, removePairFun_val_ge z i₂ h2]
      exact z.stirling (i₁ := ⟨i₁.1 + 2, by omega⟩) (i₂ := ⟨i₂.1 + 2, by omega⟩)
        (i₃ := ⟨i₃.1 + 2, by omega⟩) (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by omega)) (Fin.ext hval)

/-- Bijection between `StirlingPermutation m × Fin (2 * m + 1)` and `StirlingPermutation (m + 1)`
given by inserting two adjacent copies of `Fin.last m`. -/
def insertPairEquiv (m : ℕ) :
    StirlingPermutation m × Fin (2 * m + 1) ≃ StirlingPermutation (m + 1) where
  toFun p := p.1.insertPair p.2
  invFun z :=
    (removePair z, ⟨(z.firstPos (Fin.last m)).1, by
      have hsec := secondPos_last_eq_firstPos_succ z
      have := (z.secondPos (Fin.last m)).isLt
      omega⟩)
  left_inv p := by
    rcases p with ⟨w, k⟩
    have hfp : ((w.insertPair k).firstPos (Fin.last m)).1 = k.1 := w.firstPos_insertPair_last k
    ext1
    · rw [StirlingPermutation.ext_iff_apply]
      intro j
      ext
      change (removePairFun (w.insertPair k) j).1 = (w j).1
      by_cases hjk : j.1 < k.1
      · rw [removePairFun_val_lt (w.insertPair k) j (by omega)]
        rw [w.insertPair_apply_lt k hjk]; rfl
      · rw [removePairFun_val_ge (w.insertPair k) j (by omega)]
        rw [w.insertPair_apply_ge k (by dsimp; omega)]
        have : j.1 + 2 - 2 = j.1 := by omega
        simp [this]
    · exact Fin.ext hfp
  right_inv z := by
    rw [StirlingPermutation.ext_iff_apply]
    intro i
    let k : Fin (2 * m + 1) := ⟨(z.firstPos (Fin.last m)).1, by
      have hsec := secondPos_last_eq_firstPos_succ z
      have := (z.secondPos (Fin.last m)).isLt
      omega⟩
    have hsec := secondPos_last_eq_firstPos_succ z
    by_cases h1 : i.1 < k.1
    · rw [(removePair z).insertPair_apply_lt k h1]
      ext
      change (removePairFun z ⟨i.1, by omega⟩).1 = (z i).1
      rw [removePairFun_val_lt z ⟨i.1, by omega⟩ h1]
    · by_cases h2 : i.1 = k.1
      · have hi : i = ⟨k.1, by omega⟩ := Fin.ext h2
        rw [hi, (removePair z).insertPair_apply_fst k]
        have hi' : (⟨k.1, by omega⟩ : Fin (2 * (m + 1))) = z.firstPos (Fin.last m) := Fin.ext rfl
        rw [hi', z.apply_firstPos]
      · by_cases h3 : i.1 = k.1 + 1
        · have hi : i = ⟨k.1 + 1, by omega⟩ := Fin.ext h3
          rw [hi, (removePair z).insertPair_apply_snd k]
          have hi' : (⟨k.1 + 1, by omega⟩ : Fin (2 * (m + 1))) = z.secondPos (Fin.last m) :=
            Fin.ext hsec.symm
          rw [hi', z.apply_secondPos]
        · have hge : k.1 + 2 ≤ i.1 := by omega
          rw [(removePair z).insertPair_apply_ge k hge]
          ext
          change (removePairFun z ⟨i.1 - 2, by omega⟩).1 = (z i).1
          have hnot : ¬ (i.1 - 2 < (z.firstPos (Fin.last m)).1) := by
            change ¬ (i.1 - 2 < k.1); omega
          rw [removePairFun_val_ge z ⟨i.1 - 2, by omega⟩ hnot]
          have hi : (⟨(⟨i.1 - 2, by omega⟩ : Fin (2 * m)).1 + 2, by omega⟩ : Fin (2 * (m + 1))) =
              i := Fin.ext (by dsimp; omega)
          rw [hi]

/-- Evaluation of `insertPairEquiv`. -/
theorem insertPairEquiv_apply (m : ℕ) (p : StirlingPermutation m × Fin (2 * m + 1)) :
    insertPairEquiv m p = p.1.insertPair p.2 := by
  rfl

end Combinatorics
