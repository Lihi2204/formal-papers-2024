module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Miranda, "Cobordism of domes over
   curves", arXiv:2408.02517, https://arxiv.org/abs/2408.02517, DOI:
   https://doi.org/10.1090/proc/17333. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_02517/README.md.
-/

public import Papers.arxiv_2408_02517.Defs

/-!
# Surface Collar Gluing, Padding, and Reflexivity for Orientable Domes

This module formalizes the degenerate flat unit-rhombus dome, rhombus-count padding, cylindrical
reflexivity, boundary gluing of orientable domes along shared integral curves, and transitivity of
orientable rhombus equivalence from Sections 1–2 of Robert Miranda's *Cobordism of Domes Over
Curves* (arXiv:2408.02517).

## Main declarations

* Degenerate unit rhombus dome, padding, and reflexivity: `flatRhombus`,
  `hasOrientableDome_flatRhombus`, `IsOrientablyCobordantToRhombi.add_one`,
  `IsOrientablyRhombusEquiv.add_one`, `IsOrientablyRhombusEquiv.add_le`,
  `isOrientablyRhombusEquiv_refl`.
* Boundary-collar gluing of oriented graph surfaces: `glue_with_collar`, `bdry_reindex_eq`.

## Source correspondence

Corresponds to `dome-cobordism.tex`:
* Section 1 (`lines 82–97`): orientable dome cobordism and boundary-collar gluing.
* Section 2 (`lines 108–125`): orientable rhombus equivalence, padding by degenerate rhombi,
  and reflexivity via cylindrical domes.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_02517

/-! ### 1. Degenerate Unit Rhombus Dome, Padding, and Reflexivity -/

section PaddingAndRefl

private theorem fin_cast_val {a b : ℕ} (h : a = b) (j : Fin a) :
    (h ▸ j : Fin b).1 = j.1 := by subst h; rfl
private theorem cast_curve_vertex {a b : ℕ} (h : a = b) (γ : IntegralCurve b) (k : Fin a) :
    (h.symm ▸ γ : IntegralCurve a).vertex k = γ.vertex (h ▸ k) := by subst h; rfl
private theorem curve_vertex_eq_of_heq {n₁ n₂ : ℕ} {γ₁ : IntegralCurve n₁} {γ₂ : IntegralCurve n₂}
    (hL : n₁ = n₂) (hγ : hL ▸ γ₁ = γ₂) (k₁ : Fin n₁) (k₂ : Fin n₂) (hk : k₁.1 = k₂.1) :
    γ₁.vertex k₁ = γ₂.vertex k₂ := by subst hL; subst hγ; exact congrArg γ₁.vertex (Fin.ext hk)
private theorem curve_vertex_eq_of_idx {ι : Type*} {L : ι → ℕ} (γ : ∀ i, IntegralCurve (L i))
    {i₁ i₂ : ι} (hi : i₁ = i₂) (k₁ : Fin (L i₁)) (k₂ : Fin (L i₂)) (hk : k₁.1 = k₂.1) :
    (γ i₁).vertex k₁ = (γ i₂).vertex k₂ := by subst hi; exact congrArg (γ i₁).vertex (Fin.ext hk)
private theorem curve_vertex_eq_of_idx_cast {ι : Type*} {L : ι → ℕ} (γ : ∀ i, IntegralCurve (L i))
    {i₁ i₂ : ι} (hi : i₁ = i₂) {n₀ : ℕ} (h₁ : n₀ = L i₁) (h₂ : n₀ = L i₂) (j : Fin n₀) :
    (γ i₁).vertex (h₁ ▸ j) = (γ i₂).vertex (h₂ ▸ j) := by subst hi; rfl
private theorem unionLengths_left {m₁ m₂ : ℕ} (L₁ : Fin m₁ → ℕ) (L₂ : Fin m₂ → ℕ)
    (i : Fin (m₁ + m₂)) (hi : i.1 < m₁) : unionLengths L₁ L₂ i = L₁ ⟨i.1, hi⟩ := dite_eq_left hi
private theorem unionLengths_right {m₁ m₂ : ℕ} (L₁ : Fin m₁ → ℕ) (L₂ : Fin m₂ → ℕ)
    (i : Fin (m₁ + m₂)) (hi : ¬ i.1 < m₁) :
    unionLengths L₁ L₂ i = L₂ ⟨i.1 - m₁, by omega⟩ := dite_eq_right hi
private theorem unionCurves_vertex_left {m₁ m₂ : ℕ} {L₁ : Fin m₁ → ℕ} {L₂ : Fin m₂ → ℕ}
    (γ₁ : ∀ i : Fin m₁, IntegralCurve (L₁ i)) (γ₂ : ∀ i : Fin m₂, IntegralCurve (L₂ i))
    (i : Fin (m₁ + m₂)) (hi : i.1 < m₁) (k : Fin (unionLengths L₁ L₂ i)) :
    (unionCurves γ₁ γ₂ i).vertex k =
      (γ₁ ⟨i.1, hi⟩).vertex ((unionLengths_left L₁ L₂ i hi) ▸ k) := by
  have huc : unionCurves γ₁ γ₂ i = (if hi' : i.1 < m₁ then
      (unionLengths_left L₁ L₂ i hi').symm ▸ γ₁ ⟨i.1, hi'⟩
    else (unionLengths_right L₁ L₂ i hi').symm ▸ γ₂ ⟨i.1 - m₁, by omega⟩) := rfl
  rw [huc, dite_eq_left hi]
  exact cast_curve_vertex (unionLengths_left L₁ L₂ i hi) (γ₁ ⟨i.1, hi⟩) k
private theorem unionCurves_vertex_right {m₁ m₂ : ℕ} {L₁ : Fin m₁ → ℕ} {L₂ : Fin m₂ → ℕ}
    (γ₁ : ∀ i : Fin m₁, IntegralCurve (L₁ i)) (γ₂ : ∀ i : Fin m₂, IntegralCurve (L₂ i))
    (i : Fin (m₁ + m₂)) (hi : ¬ i.1 < m₁) (k : Fin (unionLengths L₁ L₂ i)) :
    (unionCurves γ₁ γ₂ i).vertex k =
      (γ₂ ⟨i.1 - m₁, by omega⟩).vertex ((unionLengths_right L₁ L₂ i hi) ▸ k) := by
  have huc : unionCurves γ₁ γ₂ i = (if hi' : i.1 < m₁ then
      (unionLengths_left L₁ L₂ i hi').symm ▸ γ₁ ⟨i.1, hi'⟩
    else (unionLengths_right L₁ L₂ i hi').symm ▸ γ₂ ⟨i.1 - m₁, by omega⟩) := rfl
  rw [huc, dite_eq_right hi]
  exact cast_curve_vertex (unionLengths_right L₁ L₂ i hi) (γ₂ ⟨i.1 - m₁, by omega⟩) k
private theorem fin_append_castAdd {k₁ k₂ : ℕ} {α : Type*} (ρ₁ : Fin k₁ → α) (ρ₂ : Fin k₂ → α)
    (m : ℕ) (hm : m < k₁) (hm' : m < k₁ + k₂) : Fin.append ρ₁ ρ₂ ⟨m, hm'⟩ = ρ₁ ⟨m, hm⟩ := by
  rw [(Fin.ext rfl : (⟨m, hm'⟩ : Fin (k₁ + k₂)) = Fin.castAdd k₂ ⟨m, hm⟩), Fin.append_left]
private theorem fin_append_natAdd {k₁ k₂ : ℕ} {α : Type*} (ρ₁ : Fin k₁ → α) (ρ₂ : Fin k₂ → α)
    (m : ℕ) (hm : ¬ m < k₁) (hm' : m < k₁ + k₂) :
    Fin.append ρ₁ ρ₂ ⟨m, hm'⟩ = ρ₂ ⟨m - k₁, by omega⟩ := by
  rw [(Fin.ext (by dsimp; omega) :
    (⟨m, hm'⟩ : Fin (k₁ + k₂)) = Fin.natAdd k₁ ⟨m - k₁, by omega⟩), Fin.append_right]
private theorem fin_snoc_castSucc {k : ℕ} {α : Type*} (ρ : Fin k → α) (x : α)
    (m : ℕ) (hm : m < k) (hm' : m < k + 1) :
    Fin.snoc (α := fun _ ↦ α) ρ x ⟨m, hm'⟩ = ρ ⟨m, hm⟩ := by
  rw [(Fin.ext rfl : (⟨m, hm'⟩ : Fin (k + 1)) = (⟨m, hm⟩ : Fin k).castSucc), Fin.snoc_castSucc]
private theorem fin_snoc_last {k : ℕ} {α : Type*} (ρ : Fin k → α) (x : α) (hm' : k < k + 1) :
    Fin.snoc (α := fun _ ↦ α) ρ x ⟨k, hm'⟩ = x := by
  rw [(Fin.ext rfl : (⟨k, hm'⟩ : Fin (k + 1)) = Fin.last k), Fin.snoc_last]
private theorem getElem_of_eq_ofFn {α : Type*} {n : ℕ} {L : List α} {f : Fin n → α}
    (hL : L = List.ofFn f) (idx : Fin L.length) : L[idx] = f ⟨idx.1, by
      have h1 := congrArg List.length hL; rw [List.length_ofFn] at h1; have := idx.2; omega⟩ := by
  subst hL; rw [Fin.getElem_fin, List.getElem_ofFn]

/-- The degenerate back-and-forth unit rhombus `[u, w, u, w]` for `dist u w = 1`. -/
def flatRhombus (u w : E3) (huw : dist u w = 1) : UnitRhombus where
  vertex i := match i with | ⟨0, _⟩ => u | ⟨1, _⟩ => w | ⟨2, _⟩ => u | ⟨3, _⟩ => w
  unit_edge i := by fin_cases i <;> first | exact huw | (rw [dist_comm]; exact huw)

private def flatRhombusSurface : OrientedGraphSurface 1 where
  numVerts := 2; numEdges := 4; rev e := ⟨3 - e.1, by omega⟩
  rev_rev e := by fin_cases e <;> decide
  rev_ne e := by fin_cases e <;> decide
  src e := ⟨e.1 % 2, Nat.mod_lt _ (by omega)⟩; dst e := ⟨(e.1 + 1) % 2, Nat.mod_lt _ (by omega)⟩
  src_rev e := by fin_cases e <;> decide
  numTris := 0; tri t _ := t.elim0; tri_closed t _ := t.elim0
  bdry _ := [0, 1, 2, 3]; bdry_nonempty _ := by decide
  bdry_closed i j := by fin_cases i; fin_cases j <;> decide
  oriented_edge_count e := by fin_cases e <;> decide
/-- A flat back-and-forth rhombus `[u, w, u, w]` admits a 0-triangle orientable dome. -/
theorem hasOrientableDome_flatRhombus (u w : E3) (huw : dist u w = 1) :
    HasOrientableDome (m := 1) (L := fun _ ↦ 4) (fun _ ↦ flatRhombus u w huw) := by
  let v : Fin 2 → E3 := fun x ↦ match x with | ⟨0, _⟩ => u | ⟨1, _⟩ => w
  refine ⟨flatRhombusSurface, v, fun e ↦ ?_, fun i ↦ ⟨by fin_cases i; rfl, false, fun j ↦ ?_⟩⟩
  · fin_cases e <;> first | exact huw | (rw [dist_comm]; exact huw)
  · fin_cases i; fin_cases j <;> rfl
private noncomputable def defaultFlatRhombus : UnitRhombus :=
  flatRhombus 0 (WithLp.toLp 2 ![1, 0, 0])
    (by rw [EuclideanSpace.dist_eq]; simp [Fin.sum_univ_three])
private theorem hasOrientableDome_defaultFlatRhombus :
    HasOrientableDome (m := 1) (L := fun _ ↦ 4) (fun _ ↦ defaultFlatRhombus) :=
  hasOrientableDome_flatRhombus _ _ _

/-- Padding an orientable cobordism to `k` unit rhombi by one additional flat unit rhombus. -/
theorem IsOrientablyCobordantToRhombi.add_one {n k : ℕ} {γ : IntegralCurve n}
    {ρ : Fin k → UnitRhombus} (h : IsOrientablyCobordantToRhombi γ k ρ) :
    ∃ ρ' : Fin (k + 1) → UnitRhombus, IsOrientablyCobordantToRhombi γ (k + 1) ρ' := by
  refine ⟨Fin.snoc ρ defaultFlatRhombus,
    HasOrientableDome.of_equiv (Equiv.refl (Fin ((k + 1) + 1))) (fun i ↦ ?_) (fun i j ↦ ?_)
      (HasOrientableDome.union h hasOrientableDome_defaultFlatRhombus)⟩
  · rcases i with ⟨_ | m, hi⟩; · rfl
    · by_cases hlt : m + 1 < k + 1
      · simp [unionLengths_left _ _ ⟨m + 1, hi⟩ hlt]
      · simp [unionLengths_right _ _ ⟨m + 1, hi⟩ hlt]
  · rcases i with ⟨_ | m, hi⟩
    · rw [unionCurves_vertex_left _ _ ⟨0, hi⟩ (Nat.zero_lt_succ k)]
      exact congrArg γ.vertex (Fin.ext (by simp))
    · by_cases hlt : m + 1 < k + 1
      · rw [unionCurves_vertex_left _ _ ⟨m + 1, hi⟩ hlt]
        simp only [Equiv.refl_apply]
        rw [fin_snoc_castSucc ρ defaultFlatRhombus m (by omega) (by omega)]
      · rw [unionCurves_vertex_right _ _ ⟨m + 1, hi⟩ hlt]
        have hmk : m = k := by omega
        subst hmk; simp only [Equiv.refl_apply]; rw [fin_snoc_last ρ defaultFlatRhombus (by omega)]

private def addOneL (n₁ n₂ k : ℕ) : Fin ((k + 1) + 2) → ℕ
  | ⟨0, _⟩ => n₁ | ⟨1, _⟩ => n₂ | ⟨_ + 2, _⟩ => 4
private noncomputable def addOneC {n₁ n₂ k : ℕ} (γ : IntegralCurve n₁) (η : IntegralCurve n₂)
    (ρ : Fin k → UnitRhombus) : ∀ i : Fin ((k + 1) + 2), IntegralCurve (addOneL n₁ n₂ k i)
  | ⟨0, _⟩ => γ | ⟨1, _⟩ => η
  | ⟨r + 2, hr⟩ => Fin.snoc (α := fun _ : Fin (k + 1) ↦ UnitRhombus)
      ρ defaultFlatRhombus ⟨r, Nat.lt_of_add_lt_add_right hr⟩

/-- Padding an orientable rhombus equivalence by one additional flat unit rhombus. -/
theorem IsOrientablyRhombusEquiv.add_one {n₁ n₂ k : ℕ} {γ : IntegralCurve n₁}
    {η : IntegralCurve n₂} (h : IsOrientablyRhombusEquiv k γ η) :
    IsOrientablyRhombusEquiv (k + 1) γ η := by
  rcases h with ⟨ρ, h⟩
  let e : Fin ((k + 2) + 1) ≃ Fin ((k + 1) + 2) := finCongr (by omega)
  refine ⟨Fin.snoc ρ defaultFlatRhombus,
    HasOrientableDome.of_equiv e (fun i ↦ ?_) (fun i j ↦ ?_)
      (HasOrientableDome.union h hasOrientableDome_defaultFlatRhombus)⟩
  · rcases i with ⟨_ | _ | m, hi⟩; · rfl
    · rfl
    · by_cases hlt : m + 2 < k + 2
      · simp [unionLengths_left _ _ ⟨m + 2, hi⟩ hlt, e]
      · simp [unionLengths_right _ _ ⟨m + 2, hi⟩ hlt, e]
  · rcases i with ⟨_ | _ | m, hi⟩
    · rw [unionCurves_vertex_left _ _ ⟨0, hi⟩ (Nat.zero_lt_succ (k + 1))]
      exact congrArg γ.vertex (Fin.ext (by simp only [fin_cast_val]))
    · rw [unionCurves_vertex_left _ _ ⟨1, hi⟩ (Nat.succ_lt_succ (Nat.zero_lt_succ k))]
      exact congrArg η.vertex (Fin.ext (by simp only [fin_cast_val]))
    · have hcast : e ⟨m + 2, hi⟩ = ⟨m + 2, by omega⟩ := Fin.ext rfl
      by_cases hlt : m + 2 < k + 2
      · rw [unionCurves_vertex_left _ _ ⟨m + 2, hi⟩ hlt]
        have hs := curve_vertex_eq_of_idx_cast (addOneC γ η ρ) hcast.symm
          (unionLengths_left _ _ ⟨m + 2, hi⟩ hlt)
          ((unionLengths_left _ _ ⟨m + 2, hi⟩ hlt).trans (by rw [hcast]; rfl)) j
        dsimp only [addOneC] at hs
        rw [fin_snoc_castSucc ρ defaultFlatRhombus m (by omega) (by omega)] at hs; exact hs
      · rw [unionCurves_vertex_right _ _ ⟨m + 2, hi⟩ hlt]
        have hs := curve_vertex_eq_of_idx_cast (addOneC γ η ρ) hcast.symm
          (unionLengths_right _ _ ⟨m + 2, hi⟩ hlt)
          ((unionLengths_right _ _ ⟨m + 2, hi⟩ hlt).trans (by rw [hcast]; rfl)) j
        dsimp only [addOneC] at hs; have hmk : m = k := by omega
        subst hmk; rw [fin_snoc_last ρ defaultFlatRhombus (by omega)] at hs; exact hs

/-- Monotonicity of `IsOrientablyRhombusEquiv` in the number of rhombi used. -/
theorem IsOrientablyRhombusEquiv.add_le {n₁ n₂ k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {γ : IntegralCurve n₁} {η : IntegralCurve n₂}
    (h : IsOrientablyRhombusEquiv k₁ γ η) : IsOrientablyRhombusEquiv k₂ γ η := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => simpa using h
  | succ d ih => rw [← Nat.add_assoc]; exact IsOrientablyRhombusEquiv.add_one (ih (by omega))

private theorem prevIdx_revIdx_bijective (n : ℕ) :
    Function.Bijective (fun j : Fin n ↦ prevIdx (revIdx j)) :=
  (prevIdx_bijective n).comp (revIdx_bijective n)
private noncomputable def cylEquiv (n : ℕ) :
    Fin 2 × Fin n ≃ Fin (Fintype.card (Fin 2 × Fin n)) := by
  classical exact Fintype.equivFin (Fin 2 × Fin n)
private def cylRevRaw {n : ℕ} : Fin 2 × Fin n → Fin 2 × Fin n
  | (0, k) => (1, k) | (1, k) => (0, k)
private def cylSrcRaw {n : ℕ} : Fin 2 × Fin n → Fin n | (0, k) => k | (1, k) => nextIdx k
private def cylDstRaw {n : ℕ} : Fin 2 × Fin n → Fin n | (0, k) => nextIdx k | (1, k) => k
private noncomputable def cylSurface (n : ℕ) (hn : 1 ≤ n) : OrientedGraphSurface 2 where
  numVerts := n; numEdges := Fintype.card (Fin 2 × Fin n)
  rev e := cylEquiv n (cylRevRaw ((cylEquiv n).symm e))
  rev_rev e := by
    rcases h : (cylEquiv n).symm e with ⟨b, k⟩
    rw [Equiv.symm_apply_apply]
    have he : (cylEquiv n) (b, k) = e := ((Equiv.symm_apply_eq (cylEquiv n)).mp h).symm
    fin_cases b <;> dsimp only at * <;> simp only [cylRevRaw] <;> exact he
  rev_ne e h := by
    have h1 := congrArg (cylEquiv n).symm h; rw [Equiv.symm_apply_apply] at h1
    rcases h2 : (cylEquiv n).symm e with ⟨b, k⟩
    rw [h2] at h1; fin_cases b <;> simp [cylRevRaw] at h1
  src e := cylSrcRaw ((cylEquiv n).symm e); dst e := cylDstRaw ((cylEquiv n).symm e)
  src_rev e := by
    rw [Equiv.symm_apply_apply]; rcases (cylEquiv n).symm e with ⟨b, k⟩; fin_cases b <;> rfl
  numTris := 0; tri t _ := t.elim0; tri_closed t _ := t.elim0
  bdry := ![List.ofFn (fun k : Fin n ↦ cylEquiv n (0, k)),
    List.ofFn (fun k : Fin n ↦ cylEquiv n (1, prevIdx (revIdx k)))]
  bdry_nonempty i := by
    fin_cases i <;> (intro h; have := congrArg List.length h; simp at this; omega)
  bdry_closed i := by
    refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j ↦ j.elim0) i') i
    · intro j
      have hj_len : (![List.ofFn (fun k : Fin n ↦ cylEquiv n (0, k)),
          List.ofFn (fun k : Fin n ↦ cylEquiv n (1, prevIdx (revIdx k)))] 0).length = n :=
        List.length_ofFn
      have hj_lt : j.1 < n := Nat.lt_of_lt_of_eq j.2 hj_len
      let j' : Fin n := ⟨j.1, hj_lt⟩
      change cylDstRaw ((cylEquiv n).symm (List.ofFn (fun k : Fin n ↦ cylEquiv n (0, k)))[j'.1]) =
        cylSrcRaw ((cylEquiv n).symm
          (List.ofFn (fun k : Fin n ↦ cylEquiv n (0, k)))[(nextIdx j).1])
      simp only [List.getElem_ofFn, Equiv.symm_apply_apply, cylDstRaw, cylSrcRaw]
      ext
      change (j.1 + 1) % n = (j.1 + 1) % (![List.ofFn (fun k : Fin n ↦ cylEquiv n (0, k)),
        List.ofFn (fun k : Fin n ↦ cylEquiv n (1, prevIdx (revIdx k)))] 0).length
      exact congrArg (fun m ↦ (j.1 + 1) % m) hj_len.symm
    · intro j
      have hj_len : (![List.ofFn (fun k : Fin n ↦ cylEquiv n (0, k)),
          List.ofFn (fun k : Fin n ↦ cylEquiv n (1, prevIdx (revIdx k)))]
          (Fin.succ 0)).length = n :=
        List.length_ofFn
      have hj_lt : j.1 < n := Nat.lt_of_lt_of_eq j.2 hj_len
      have hnj_lt : (nextIdx j).1 < n := Nat.lt_of_lt_of_eq (nextIdx j).2 hj_len
      let j' : Fin n := ⟨j.1, hj_lt⟩
      change cylDstRaw ((cylEquiv n).symm
          (List.ofFn (fun k : Fin n ↦ cylEquiv n (1, prevIdx (revIdx k))))[j'.1]) =
        cylSrcRaw ((cylEquiv n).symm
          (List.ofFn (fun k : Fin n ↦ cylEquiv n (1, prevIdx (revIdx k))))[(nextIdx j).1])
      simp only [List.getElem_ofFn, Equiv.symm_apply_apply, cylDstRaw, cylSrcRaw]
      have hnj : (⟨(nextIdx j).1, hnj_lt⟩ : Fin n) = nextIdx j' := by
        ext
        change (j.1 + 1) % (![List.ofFn (fun k : Fin n ↦ cylEquiv n (0, k)),
          List.ofFn (fun k : Fin n ↦ cylEquiv n (1, prevIdx (revIdx k)))] (Fin.succ 0)).length =
          (j.1 + 1) % n
        exact congrArg (fun m ↦ (j.1 + 1) % m) hj_len
      rw [hnj, revIdx_nextIdx, nextIdx_prevIdx]
  oriented_edge_count e := by
    classical
    rcases hEr : (cylEquiv n).symm e with ⟨b, k₀⟩
    have he : e = cylEquiv n (b, k₀) := by rw [← hEr, Equiv.apply_symm_apply]
    subst he; simp only [Fin.sum_univ_two,
      Finset.sum_eq_zero (fun (t : Fin 0) _ ↦ t.elim0), zero_add, Matrix.cons_val_zero,
      Matrix.cons_val_one, List.map_ofFn, List.count_ofFn, Function.comp_def,
      Equiv.symm_apply_apply]
    fin_cases b <;> dsimp only at *
    · have h0 : (Finset.univ.filter fun k : Fin n ↦
          cylEquiv n (cylRevRaw (0, k)) = cylEquiv n (⟨0, by decide⟩, k₀)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ ↦ by
          rw [(cylEquiv n).injective.eq_iff]; intro h; cases h)
      have h1 : (Finset.univ.filter fun k : Fin n ↦
          cylEquiv n (cylRevRaw (1, prevIdx (revIdx k))) =
            cylEquiv n (⟨0, by decide⟩, k₀)).card = 1 := by
        rw [Finset.card_eq_one]; refine ⟨revIdx (nextIdx k₀), ?_⟩; ext k
        have hzero : ((0 : Fin 2) = ⟨0, by decide⟩) ↔ True := iff_true_intro rfl
        simp only [cylRevRaw, (cylEquiv n).injective.eq_iff, Prod.mk.injEq, hzero, true_and,
          Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton]
        refine ⟨fun hk ↦ ?_, fun hk ↦ by subst hk; rw [revIdx_revIdx, prevIdx_nextIdx]⟩
        have h := congrArg (fun x ↦ revIdx (nextIdx x)) hk
        rwa [nextIdx_prevIdx, revIdx_revIdx] at h
      rw [h0, h1]
    · have h0 : (Finset.univ.filter fun k : Fin n ↦
          cylEquiv n (cylRevRaw (0, k)) = cylEquiv n (⟨1, by decide⟩, k₀)).card = 1 := by
        rw [Finset.card_eq_one]; refine ⟨k₀, ?_⟩; ext k
        simp [cylRevRaw, (cylEquiv n).injective.eq_iff]
      have h1 : (Finset.univ.filter fun k : Fin n ↦
          cylEquiv n (cylRevRaw (1, prevIdx (revIdx k))) =
            cylEquiv n (⟨1, by decide⟩, k₀)).card = 0 :=
        Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun k _ ↦ by
          rw [(cylEquiv n).injective.eq_iff]; intro h; cases h)
      rw [h0, h1]

/-- Any nonempty integral curve is orientably rhombus equivalent to itself using `0` rhombi. -/
theorem isOrientablyRhombusEquiv_refl {n : ℕ} (hn : 1 ≤ n) (γ : IntegralCurve n) :
    IsOrientablyRhombusEquiv 0 γ γ := by
  have hj_val : ∀ {a b : ℕ} (h : a = b) (x : Fin a), (h ▸ x : Fin b).1 = x.1 := by
    intro a b h x; subst h; rfl
  refine ⟨Fin.elim0, cylSurface n hn, γ.vertex, ?_, fun i ↦ ?_⟩
  · intro e; dsimp only [cylSurface]; rcases (cylEquiv n).symm e with ⟨b, k⟩; fin_cases b
    · exact γ.unit_edge k
    · rw [dist_comm]; exact γ.unit_edge k
  · refine Fin.cases ?_ (fun i' ↦ Fin.cases ?_ (fun j ↦ j.elim0) i') i
    · have hlen0 : ((cylSurface n hn).bdry 0).length = n := by simp [cylSurface]
      refine ⟨hlen0, false, fun j ↦ ?_⟩; simp only [Bool.false_eq_true, ↓reduceIte]
      rw [getElem_of_eq_ofFn (rfl : (cylSurface n hn).bdry 0 = _)]
      dsimp only [cylSurface]; rw [Equiv.symm_apply_apply]; dsimp only [cylSrcRaw]
      exact congrArg γ.vertex (Fin.ext (hj_val _ j))
    · have hlen1 : ((cylSurface n hn).bdry (Fin.succ 0)).length = n := by simp [cylSurface]
      refine ⟨hlen1, true, fun j ↦ ?_⟩; simp only [↓reduceIte, IntegralCurve.reverse_vertex]
      rw [getElem_of_eq_ofFn (rfl : (cylSurface n hn).bdry (Fin.succ 0) = _)]
      dsimp only [cylSurface]; rw [Equiv.symm_apply_apply]; dsimp only [cylSrcRaw]
      change γ.vertex (nextIdx (prevIdx (revIdx _))) = γ.vertex (revIdx ⟨j.1, j.2⟩)
      rw [nextIdx_prevIdx]
      congr 2; exact Fin.ext (hj_val _ j)

end PaddingAndRefl

/-! ### 2. Gluing Orientable Domes and Transitivity of Rhombus Equivalence -/

section GluingAndTransitivity

private def flipTri {m : ℕ} (S : OrientedGraphSurface m) (t : Fin S.numTris) (k : Fin 3) :
    Fin S.numEdges := match k with
  | ⟨0, _⟩ => S.rev (S.tri t 0) | ⟨1, _⟩ => S.rev (S.tri t 2) | ⟨2, _⟩ => S.rev (S.tri t 1)
private def flipBdry {m : ℕ} (S : OrientedGraphSurface m) (i : Fin m) : List (Fin S.numEdges) :=
  List.ofFn (fun k : Fin (S.bdry i).length ↦ S.rev ((S.bdry i)[prevIdx (revIdx k)]))
private theorem count_map_rev {m : ℕ} (S : OrientedGraphSurface m) (L : List (Fin S.numEdges))
    (e : Fin S.numEdges) : (L.map S.rev).count e = L.count (S.rev e) := by
  have h := List.count_map_of_injective L S.rev (Function.Involutive.injective S.rev_rev) (S.rev e)
  rwa [S.rev_rev] at h
private def flipOrientation {m : ℕ} (S : OrientedGraphSurface m) : OrientedGraphSurface m where
  numVerts := S.numVerts; numEdges := S.numEdges; rev := S.rev; rev_rev := S.rev_rev
  rev_ne := S.rev_ne; src := S.src; dst := S.dst; src_rev := S.src_rev; numTris := S.numTris
  tri := flipTri S
  tri_closed t k := by
    fin_cases k
    · rw [(by decide : nextIdx (⟨0, by omega⟩ : Fin 3) = ⟨1, by omega⟩)]
      simp only [flipTri, S.dst_rev, S.src_rev]; exact (S.tri_closed t 2).symm
    · rw [(by decide : nextIdx (⟨1, by omega⟩ : Fin 3) = ⟨2, by omega⟩)]
      simp only [flipTri, S.dst_rev, S.src_rev]; exact (S.tri_closed t 1).symm
    · rw [(by decide : nextIdx (⟨2, by omega⟩ : Fin 3) = ⟨0, by omega⟩)]
      simp only [flipTri, S.dst_rev, S.src_rev]; exact (S.tri_closed t 0).symm
  bdry := flipBdry S
  bdry_nonempty i h := S.bdry_nonempty i (List.length_eq_zero_iff.mp (by
    have hl := congrArg List.length h; simpa [flipBdry] using hl))
  bdry_closed i j := by
    let j' : Fin (S.bdry i).length := ⟨j.1, by simpa [flipBdry] using j.2⟩
    have hnj : (⟨(nextIdx j).1, by simpa [flipBdry] using (nextIdx j).2⟩ :
        Fin (S.bdry i).length) = nextIdx j' := by
      ext; simp only [nextIdx_val]; congr 1; simp [flipBdry]
    rw [getElem_of_eq_ofFn (rfl : flipBdry S i = _),
      getElem_of_eq_ofFn (rfl : flipBdry S i = _), hnj, S.dst_rev, S.src_rev]
    have hbdry_eq : (S.bdry i)[prevIdx (revIdx (nextIdx j'))] =
        (S.bdry i)[prevIdx (prevIdx (revIdx j'))] :=
      congrArg (fun k : Fin (S.bdry i).length ↦ (S.bdry i)[k]) (by rw [revIdx_nextIdx])
    have hnext_eq : (S.bdry i)[nextIdx (prevIdx (prevIdx (revIdx j')))] =
        (S.bdry i)[prevIdx (revIdx j')] :=
      congrArg (fun k : Fin (S.bdry i).length ↦ (S.bdry i)[k]) (nextIdx_prevIdx _)
    change S.src ((S.bdry i)[prevIdx (revIdx j')]) =
      S.dst ((S.bdry i)[prevIdx (revIdx (nextIdx j'))])
    rw [hbdry_eq, S.bdry_closed i (prevIdx (prevIdx (revIdx j'))), hnext_eq]
  oriented_edge_count e := by
    have hiff : ∀ x, (S.rev x = e) ↔ (x = S.rev e) :=
      fun x ↦ ⟨fun h ↦ by rw [← h, S.rev_rev], fun h ↦ by rw [h, S.rev_rev]⟩
    have htri : (∑ t : Fin S.numTris, ∑ k : Fin 3, if flipTri S t k = e then 1 else 0) =
        ∑ t : Fin S.numTris, ∑ k : Fin 3, if S.tri t k = S.rev e then 1 else 0 :=
      Finset.sum_congr rfl fun t _ ↦ by simp only [Fin.sum_univ_three, flipTri, hiff]; omega
    have hbdry : (∑ i : Fin m, ((flipBdry S i).map S.rev).count e) =
        ∑ i : Fin m, ((S.bdry i).map S.rev).count (S.rev e) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [count_map_rev, count_map_rev, S.rev_rev]; dsimp only [flipBdry]; rw [List.count_ofFn]
      have hbij := prevIdx_revIdx_bijective (S.bdry i).length
      have hcnt : (Finset.univ.filter fun k : Fin (S.bdry i).length ↦
          S.rev ((S.bdry i)[prevIdx (revIdx k)]) = S.rev e).card =
          (Finset.univ.filter fun k : Fin (S.bdry i).length ↦ (S.bdry i)[k.1] = e).card := by
        refine Finset.card_bij (fun k _ ↦ prevIdx (revIdx k))
          (fun _ hk ↦ by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
            exact (Function.Involutive.injective S.rev_rev) hk)
          (fun _ _ _ _ h ↦ hbij.1 h) (fun k hk ↦ ?_)
        obtain ⟨k₀, rfl⟩ := hbij.2 k; refine ⟨k₀, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.getElem_fin] at hk ⊢; rw [hk]
      rw [hcnt, ← List.count_ofFn (f := fun k : Fin (S.bdry i).length ↦ (S.bdry i)[k.1]),
        List.ofFn_getElem]
    rw [htri, hbdry]; exact S.oriented_edge_count (S.rev e)

private theorem flipBdry_vertex_eq {m n : ℕ} (S : OrientedGraphSurface m)
    (v : Fin S.numVerts → E3) (i : Fin m) {γ : IntegralCurve n}
    (hlen : (S.bdry i).length = n) (rev : Bool)
    (hv : ∀ j : Fin n, v (S.src ((S.bdry i)[hlen.symm ▸ j])) =
      (if rev then γ.reverse else γ).vertex j) (j : Fin n) :
    v ((flipOrientation S).src (((flipOrientation S).bdry i)[
      (show ((flipOrientation S).bdry i).length = n by simp [flipOrientation, flipBdry,
        hlen]).symm ▸ j])) = (if !rev then γ.reverse else γ).vertex j := by
  let hlen' : ((flipOrientation S).bdry i).length = n := by simp [flipOrientation, flipBdry, hlen]
  let j' : Fin (S.bdry i).length := ⟨j.1, hlen ▸ j.2⟩
  change v (S.src ((flipBdry S i)[hlen'.symm ▸ j])) = _
  simp only [flipBdry, Fin.getElem_fin, List.getElem_ofFn, S.src_rev]
  have hidx_eq : (⟨(hlen'.symm ▸ j).1, by rw [fin_cast_val]; exact hlen ▸ j.2⟩ :
      Fin (S.bdry i).length) = j' := Fin.ext (fin_cast_val hlen'.symm j)
  rw [hidx_eq, ← Fin.getElem_fin, S.bdry_closed i (prevIdx (revIdx j'))]
  have hbdry_eq : (S.bdry i)[nextIdx (prevIdx (revIdx j'))] =
      (S.bdry i)[hlen.symm ▸ revIdx j] :=
    congrArg (fun k : Fin (S.bdry i).length ↦ (S.bdry i)[k])
      (Fin.ext (by simp [nextIdx_prevIdx, revIdx_val, fin_cast_val, hlen, j']))
  rw [hbdry_eq, hv (revIdx j)]; cases rev <;> simp

private theorem flipBdry_simple {m : ℕ} (S : OrientedGraphSurface m) (i : Fin m)
    (hsim : ∀ e ∈ S.bdry i, S.rev e ∉ S.bdry i) :
    ∀ e ∈ (flipOrientation S).bdry i, (flipOrientation S).rev e ∉ (flipOrientation S).bdry i := by
  intro e he hrev; dsimp only [flipOrientation, flipBdry] at he hrev
  obtain ⟨k₁, rfl⟩ := List.mem_ofFn.mp he; obtain ⟨k₂, hk₂⟩ := List.mem_ofFn.mp hrev
  rw [S.rev_rev] at hk₂; exact hsim _ (List.getElem_mem _) (hk₂ ▸ List.getElem_mem _)
private theorem not_mem_other_bdry {m : ℕ} (S : OrientedGraphSurface m) {i₁ i₂ : Fin m}
    (hne : i₁ ≠ i₂) {x : Fin S.numEdges} (hx : x ∈ S.bdry i₁) : x ∉ S.bdry i₂ := by
  intro hmem
  have hcnt1 : 1 ≤ ((S.bdry i₁).map S.rev).count (S.rev x) := by
    rw [count_map_rev, S.rev_rev]; exact List.count_pos_iff.mpr hx
  have hcnt2 : 1 ≤ ((S.bdry i₂).map S.rev).count (S.rev x) := by
    rw [count_map_rev, S.rev_rev]; exact List.count_pos_iff.mpr hmem
  have hsum : 2 ≤ ∑ i : Fin m, ((S.bdry i).map S.rev).count (S.rev x) := by
    have := Finset.add_le_sum (f := fun i : Fin m ↦ ((S.bdry i).map S.rev).count (S.rev x))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i₁) (Finset.mem_univ i₂) hne; omega
  have := S.oriented_edge_count (S.rev x); omega
private theorem tri_rev_not_mem_bdry {m : ℕ} (S : OrientedGraphSurface m) (i : Fin m)
    (t : Fin S.numTris) (k : Fin 3) : S.rev (S.tri t k) ∉ S.bdry i := by
  intro hmem
  have hk : (1 : ℕ) ≤ ∑ k' : Fin 3, if S.tri t k' = S.tri t k then 1 else 0 := by
    simpa using Finset.single_le_sum (f := fun k' : Fin 3 ↦ if S.tri t k' = S.tri t k then 1 else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
  have htri : 1 ≤ ∑ t' : Fin S.numTris, ∑ k' : Fin 3, if S.tri t' k' = S.tri t k then 1 else 0 :=
    hk.trans (Finset.single_le_sum
      (f := fun t' : Fin S.numTris ↦ ∑ k' : Fin 3, if S.tri t' k' = S.tri t k then 1 else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ t))
  have hbdry : 1 ≤ ∑ i' : Fin m, ((S.bdry i').map S.rev).count (S.tri t k) := by
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i' : Fin m ↦ ((S.bdry i').map S.rev).count (S.tri t k))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
    rw [count_map_rev]; exact List.count_pos_iff.mpr hmem
  have := S.oriented_edge_count (S.tri t k); omega
private theorem bdry_nodup {m : ℕ} (S : OrientedGraphSurface m) (i : Fin m) : (S.bdry i).Nodup := by
  rw [List.nodup_iff_count_le_one]; intro x
  have hbdry : ((S.bdry i).map S.rev).count (S.rev x) ≤
      ∑ i' : Fin m, ((S.bdry i').map S.rev).count (S.rev x) :=
    Finset.single_le_sum (f := fun i' : Fin m ↦ ((S.bdry i').map S.rev).count (S.rev x))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  rw [count_map_rev, S.rev_rev] at hbdry; have := S.oriented_edge_count (S.rev x); omega
private theorem bdry_getElem_inj {m : ℕ} (S : OrientedGraphSurface m) (i : Fin m)
    {n : ℕ} (hlen : (S.bdry i).length = n) :
    Function.Injective (fun j : Fin n ↦ (S.bdry i)[hlen.symm ▸ j]) := by
  intro j₁ j₂ hEq
  have hinj := List.nodup_iff_injective_getElem.mp (bdry_nodup S i)
  have hEq' : (S.bdry i)[j₁.1] = (S.bdry i)[j₂.1] := by
    simpa [Fin.getElem_fin, fin_cast_val] using hEq
  exact Fin.ext (congrArg (@Fin.val (S.bdry i).length)
    (@hinj ⟨j₁.1, hlen ▸ j₁.2⟩ ⟨j₂.1, hlen ▸ j₂.2⟩ hEq'))
private theorem mem_bdry_iff_exists_fin {m : ℕ} (S : OrientedGraphSurface m) (i : Fin m)
    {n : ℕ} (hlen : (S.bdry i).length = n) (e : Fin S.numEdges) :
    e ∈ S.bdry i ↔ ∃ j : Fin n, (S.bdry i)[hlen.symm ▸ j] = e := by
  rw [List.mem_iff_getElem]
  exact ⟨fun ⟨k, hk, hEq⟩ ↦ ⟨⟨k, by omega⟩, by simpa [Fin.getElem_fin, fin_cast_val] using hEq⟩,
    fun ⟨j, hEq⟩ ↦ ⟨j.1, by omega, by simpa [Fin.getElem_fin, fin_cast_val] using hEq⟩⟩

private theorem count_pmap_eq_count {α β : Type*} [DecidableEq α] [DecidableEq β]
    {P : α → Prop} (l : List α) (hl : ∀ z ∈ l, P z) (f : ∀ z, P z → β) (y : β) (x : α)
    (hf : ∀ z ∈ l, ∀ hz, f z hz = y ↔ z = x) :
    (l.pmap f hl).count y = l.count x := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases hax : a = x
    · subst hax
      have hfa : f a (hl a List.mem_cons_self) = y := (hf a List.mem_cons_self _).mpr rfl
      simp only [List.pmap_cons, List.count_cons, hfa, beq_self_eq_true, ↓reduceIte]
      exact congrArg (· + 1) (ih (fun z hz ↦ hl z (List.mem_cons_of_mem a hz))
        (fun z hz ↦ hf z (List.mem_cons_of_mem a hz)))
    · have hfa : f a (hl a List.mem_cons_self) ≠ y :=
        fun h ↦ hax ((hf a List.mem_cons_self _).mp h)
      simp only [List.pmap_cons, List.count_cons, beq_eq_false_iff_ne.mpr hax,
        beq_eq_false_iff_ne.mpr hfa, Bool.false_eq_true, ↓reduceIte, add_zero]
      exact ih (fun z hz ↦ hl z (List.mem_cons_of_mem a hz))
        (fun z hz ↦ hf z (List.mem_cons_of_mem a hz))

private theorem getElem_pmap_of_eq {α β : Type*} {P : α → Prop} {L : List β}
    {l : List α} {hl : ∀ z ∈ l, P z} {f : ∀ z, P z → β}
    (hL : L = l.pmap f hl) {n : ℕ} (hlen : l.length = n) (hlen' : L.length = n) (j : Fin n) :
    L[hlen'.symm ▸ j] = f (l[(hlen.symm ▸ j : Fin l.length)]) (hl _ (List.getElem_mem _)) := by
  subst hL; simp only [Fin.getElem_fin, List.getElem_pmap]
  congr 1; simp only [fin_cast_val]

private theorem bdry_reindex_vertex {m n₀ n' : ℕ} (S : OrientedGraphSurface m)
    (v : Fin S.numVerts → E3) (idx : Fin m) {γ₀ : IntegralCurve n₀} {γ' : IntegralCurve n'}
    (hL : n₀ = n') (huc : ∀ k : Fin n₀, γ₀.vertex k = γ'.vertex (hL ▸ k))
    (hlen : (S.bdry idx).length = n₀) (rev : Bool)
    (hv : ∀ j : Fin n₀, v (S.src ((S.bdry idx)[hlen.symm ▸ j])) =
      (if rev then γ₀.reverse else γ₀).vertex j) (k : Fin n') :
    v (S.src ((S.bdry idx)[(hlen.trans hL).symm ▸ k])) =
      (if rev then γ'.reverse else γ').vertex k := by
  have hbdry_eq : (S.bdry idx)[(hlen.trans hL).symm ▸ k] =
      (S.bdry idx)[hlen.symm ▸ (hL.symm ▸ k)] :=
    congrArg (fun j : Fin (S.bdry idx).length ↦ (S.bdry idx)[j]) (Fin.ext (by simp [fin_cast_val]))
  rw [hbdry_eq, hv (hL.symm ▸ k)]; cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [huc (hL.symm ▸ k)]; exact congrArg γ'.vertex (Fin.ext (by simp [fin_cast_val]))
  · simp only [↓reduceIte, IntegralCurve.reverse_vertex]; rw [huc (revIdx (hL.symm ▸ k))]
    exact congrArg γ'.vertex (Fin.ext (by simp [revIdx_val, fin_cast_val, hL]))

private theorem align_right_dome {m₂ n : ℕ} {L₂ : Fin m₂ → ℕ}
    {γ₂ : ∀ i : Fin m₂, IntegralCurve (L₂ i)} {η : IntegralCurve n}
    (h₂ : HasOrientableDome (m := 1 + m₂)
      (L := unionLengths (fun _ : Fin 1 ↦ n) L₂) (unionCurves (fun _ : Fin 1 ↦ η) γ₂)) :
    ∃ (S₂ : OrientedGraphSurface (1 + m₂)) (v₂ : Fin S₂.numVerts → E3),
      (∀ e : Fin S₂.numEdges, dist (v₂ (S₂.src e)) (v₂ (S₂.dst e)) = 1) ∧
      (∃ hlen₂ : (S₂.bdry 0).length = n,
        ∀ j : Fin n, v₂ (S₂.src ((S₂.bdry 0)[hlen₂.symm ▸ j])) = η.vertex j) ∧
      (∀ i : Fin m₂, ∃ (hlen : (S₂.bdry (Fin.natAdd 1 i)).length = L₂ i) (rev : Bool),
        ∀ j : Fin (L₂ i), v₂ (S₂.src ((S₂.bdry (Fin.natAdd 1 i))[hlen.symm ▸ j])) =
          (if rev then (γ₂ i).reverse else γ₂ i).vertex j) := by
  rcases h₂ with ⟨S₂, v₂, hunit₂, hb₂⟩
  have h0_len : unionLengths (fun _ : Fin 1 ↦ n) L₂ 0 = n :=
    unionLengths_left (fun _ : Fin 1 ↦ n) L₂ 0 Nat.zero_lt_one
  obtain ⟨hlen₂, rev₂, hv₂⟩ := hb₂ 0
  have hv₂_aligned : ∀ k : Fin n,
      v₂ (S₂.src ((S₂.bdry 0)[(hlen₂.trans h0_len).symm ▸ k])) =
        (if rev₂ then η.reverse else η).vertex k :=
    bdry_reindex_vertex S₂ v₂ 0 h0_len
      (unionCurves_vertex_left (fun _ : Fin 1 ↦ η) γ₂ 0 Nat.zero_lt_one) hlen₂ rev₂ hv₂
  have hrest_aligned : ∀ i : Fin m₂,
      ∃ (hlen : (S₂.bdry (Fin.natAdd 1 i)).length = L₂ i) (rev : Bool),
        ∀ k : Fin (L₂ i), v₂ (S₂.src ((S₂.bdry (Fin.natAdd 1 i))[hlen.symm ▸ k])) =
          (if rev then (γ₂ i).reverse else γ₂ i).vertex k := fun i ↦ by
    obtain ⟨hlen, rev, hv⟩ := hb₂ (Fin.natAdd 1 i)
    have hidx : (⟨(Fin.natAdd 1 i).1 - 1, by simp⟩ : Fin m₂) = i := Fin.ext (by simp)
    have hL : unionLengths (fun _ : Fin 1 ↦ n) L₂ (Fin.natAdd 1 i) = L₂ i := by
      rw [unionLengths_right (fun _ : Fin 1 ↦ n) L₂ (Fin.natAdd 1 i) (by simp), hidx]
    exact ⟨hlen.trans hL, rev, bdry_reindex_vertex S₂ v₂ (Fin.natAdd 1 i) hL (fun k ↦ by
      rw [unionCurves_vertex_right (fun _ : Fin 1 ↦ η) γ₂ (Fin.natAdd 1 i) (by simp) k]
      exact curve_vertex_eq_of_idx γ₂ hidx _ _ (by simp [fin_cast_val])) hlen rev hv⟩
  cases rev₂
  · exact ⟨S₂, v₂, hunit₂, ⟨hlen₂.trans h0_len, fun j ↦ by simpa using hv₂_aligned j⟩,
      hrest_aligned⟩
  · refine ⟨flipOrientation S₂, v₂, hunit₂,
      ⟨by simp [flipOrientation, flipBdry, hlen₂, h0_len], fun j ↦ ?_⟩, fun i ↦ ?_⟩
    · simpa using flipBdry_vertex_eq S₂ v₂ 0 (hlen₂.trans h0_len) true hv₂_aligned j
    · obtain ⟨hlen, rev, hv⟩ := hrest_aligned i
      exact ⟨by simp [flipOrientation, flipBdry, hlen], !rev,
        fun j ↦ flipBdry_vertex_eq S₂ v₂ (Fin.natAdd 1 i) hlen rev hv j⟩

private structure CollarGlueCtx (m₁ m₂ n : ℕ) where
  S₁ : OrientedGraphSurface (m₁ + 1)
  v₁ : Fin S₁.numVerts → E3
  S₂ : OrientedGraphSurface (1 + m₂)
  v₂ : Fin S₂.numVerts → E3
  hlen₁ : (S₁.bdry (Fin.last m₁)).length = n
  hlen₂ : (S₂.bdry 0).length = n
  hsimple₁ : ∀ e ∈ S₁.bdry (Fin.last m₁), S₁.rev e ∉ S₁.bdry (Fin.last m₁)
  hdisj₁ : ∀ (i₁ : Fin m₁) (x : Fin S₁.numEdges),
    x ∈ S₁.bdry i₁.castSucc → S₁.rev x ∉ S₁.bdry (Fin.last m₁)
  hv_src_dst : ∀ j : Fin n,
    v₁ (S₁.src ((S₁.bdry (Fin.last m₁))[hlen₁.symm ▸ j])) =
      v₂ (S₂.dst ((S₂.bdry 0)[hlen₂.symm ▸ prevIdx (revIdx j)]))
  hv_dst_src : ∀ j : Fin n,
    v₁ (S₁.dst ((S₁.bdry (Fin.last m₁))[hlen₁.symm ▸ j])) =
      v₂ (S₂.src ((S₂.bdry 0)[hlen₂.symm ▸ prevIdx (revIdx j)]))

section CollarCtx
variable {m₁ m₂ n : ℕ}

private def CollarGlueCtx.e₁ (C : CollarGlueCtx m₁ m₂ n) (j : Fin n) : Fin C.S₁.numEdges :=
  (C.S₁.bdry (Fin.last m₁))[C.hlen₁.symm ▸ j]
private def CollarGlueCtx.e₂ (C : CollarGlueCtx m₁ m₂ n) (j : Fin n) : Fin C.S₂.numEdges :=
  (C.S₂.bdry 0)[C.hlen₂.symm ▸ prevIdx (revIdx j)]
private theorem CollarGlueCtx.e₁_mem (C : CollarGlueCtx m₁ m₂ n) (j : Fin n) :
    C.e₁ j ∈ C.S₁.bdry (Fin.last m₁) := List.getElem_mem _
private theorem CollarGlueCtx.e₂_mem (C : CollarGlueCtx m₁ m₂ n) (j : Fin n) :
    C.e₂ j ∈ C.S₂.bdry 0 := List.getElem_mem _
private theorem CollarGlueCtx.e₁_inj (C : CollarGlueCtx m₁ m₂ n) : Function.Injective C.e₁ :=
  bdry_getElem_inj C.S₁ (Fin.last m₁) C.hlen₁
private theorem CollarGlueCtx.e₂_inj (C : CollarGlueCtx m₁ m₂ n) : Function.Injective C.e₂ :=
  (bdry_getElem_inj C.S₂ 0 C.hlen₂).comp (prevIdx_revIdx_bijective n).1
private theorem CollarGlueCtx.ex₁ (C : CollarGlueCtx m₁ m₂ n) (x : Fin C.S₁.numEdges)
    (hx : x ∈ C.S₁.bdry (Fin.last m₁)) : ∃ j : Fin n, C.e₁ j = x :=
  (mem_bdry_iff_exists_fin C.S₁ (Fin.last m₁) C.hlen₁ x).mp hx
private theorem CollarGlueCtx.ex₂ (C : CollarGlueCtx m₁ m₂ n) (y : Fin C.S₂.numEdges)
    (hy : y ∈ C.S₂.bdry 0) : ∃ j : Fin n, C.e₂ j = y := by
  obtain ⟨j, hj⟩ := (mem_bdry_iff_exists_fin C.S₂ 0 C.hlen₂ y).mp hy
  obtain ⟨j', rfl⟩ := (prevIdx_revIdx_bijective n).2 j; exact ⟨j', hj⟩
private def CollarGlueCtx.VRel (C : CollarGlueCtx m₁ m₂ n) :
    (Fin C.S₁.numVerts ⊕ Fin C.S₂.numVerts) → (Fin C.S₁.numVerts ⊕ Fin C.S₂.numVerts) → Prop :=
  fun x y ↦
    (∃ j : Fin n, x = Sum.inl (C.S₁.src (C.e₁ j)) ∧ y = Sum.inr (C.S₂.dst (C.e₂ j))) ∨
    (∃ j : Fin n, x = Sum.inl (C.S₁.dst (C.e₁ j)) ∧ y = Sum.inr (C.S₂.src (C.e₂ j)))
private noncomputable def CollarGlueCtx.numVerts (C : CollarGlueCtx m₁ m₂ n) : ℕ :=
  Nat.card (Quot C.VRel)
private noncomputable def CollarGlueCtx.equivV (C : CollarGlueCtx m₁ m₂ n) :
    Quot C.VRel ≃ Fin C.numVerts :=
  have : Finite (Quot C.VRel) := Finite.of_surjective (Quot.mk C.VRel) Quot.exists_rep
  Finite.equivFin (Quot C.VRel)
private noncomputable def CollarGlueCtx.qV (C : CollarGlueCtx m₁ m₂ n)
    (x : Fin C.S₁.numVerts ⊕ Fin C.S₂.numVerts) : Fin C.numVerts := C.equivV (Quot.mk C.VRel x)
private theorem CollarGlueCtx.qV_src_dst (C : CollarGlueCtx m₁ m₂ n) (j : Fin n) :
    C.qV (Sum.inl (C.S₁.src (C.e₁ j))) = C.qV (Sum.inr (C.S₂.dst (C.e₂ j))) :=
  congrArg C.equivV (Quot.sound (Or.inl ⟨j, rfl, rfl⟩))
private theorem CollarGlueCtx.qV_dst_src (C : CollarGlueCtx m₁ m₂ n) (j : Fin n) :
    C.qV (Sum.inl (C.S₁.dst (C.e₁ j))) = C.qV (Sum.inr (C.S₂.src (C.e₂ j))) :=
  congrArg C.equivV (Quot.sound (Or.inr ⟨j, rfl, rfl⟩))
private noncomputable def CollarGlueCtx.vGlue (C : CollarGlueCtx m₁ m₂ n) (u : Fin C.numVerts) :
    E3 :=
  Quot.lift (Sum.elim C.v₁ C.v₂) (by
    rintro x y (⟨j, rfl, rfl⟩ | ⟨j, rfl, rfl⟩); · exact C.hv_src_dst j
    · exact C.hv_dst_src j) (C.equivV.symm u)
private theorem CollarGlueCtx.vGlue_qV_inl (C : CollarGlueCtx m₁ m₂ n) (u : Fin C.S₁.numVerts) :
    C.vGlue (C.qV (Sum.inl u)) = C.v₁ u := by simp [vGlue, qV]
private theorem CollarGlueCtx.vGlue_qV_inr (C : CollarGlueCtx m₁ m₂ n) (u : Fin C.S₂.numVerts) :
    C.vGlue (C.qV (Sum.inr u)) = C.v₂ u := by simp [vGlue, qV]
private abbrev CollarGlueCtx.ERaw (C : CollarGlueCtx m₁ m₂ n) : Type :=
  {x : Fin C.S₁.numEdges //
    x ∉ C.S₁.bdry (Fin.last m₁) ∧ C.S₁.rev x ∉ C.S₁.bdry (Fin.last m₁)} ⊕ Fin C.S₂.numEdges
private noncomputable def CollarGlueCtx.equivE (C : CollarGlueCtx m₁ m₂ n) :
    C.ERaw ≃ Fin (Fintype.card C.ERaw) := by classical exact Fintype.equivFin C.ERaw
private def CollarGlueCtx.revRaw (C : CollarGlueCtx m₁ m₂ n) : C.ERaw → C.ERaw
  | Sum.inl ⟨x, h1, h2⟩ => Sum.inl ⟨C.S₁.rev x, h2, by rwa [C.S₁.rev_rev]⟩
  | Sum.inr y => Sum.inr (C.S₂.rev y)
private theorem CollarGlueCtx.revRaw_rev (C : CollarGlueCtx m₁ m₂ n) (e : C.ERaw) :
    C.revRaw (C.revRaw e) = e := by
  rcases e with ⟨x, _, _⟩ | y <;> simp [CollarGlueCtx.revRaw, C.S₁.rev_rev, C.S₂.rev_rev]
private theorem CollarGlueCtx.revRaw_ne (C : CollarGlueCtx m₁ m₂ n) (e : C.ERaw) :
    C.revRaw e ≠ e := by
  rcases e with ⟨x, _, _⟩ | y
  · exact fun h ↦ C.S₁.rev_ne x (congrArg Subtype.val (Sum.inl.inj h))
  · exact fun h ↦ C.S₂.rev_ne y (Sum.inr.inj h)
private noncomputable def CollarGlueCtx.srcRaw (C : CollarGlueCtx m₁ m₂ n) : C.ERaw → Fin C.numVerts
  | Sum.inl ⟨x, _⟩ => C.qV (Sum.inl (C.S₁.src x))
  | Sum.inr y => C.qV (Sum.inr (C.S₂.src y))
private noncomputable def CollarGlueCtx.dstRaw (C : CollarGlueCtx m₁ m₂ n) : C.ERaw → Fin C.numVerts
  | Sum.inl ⟨x, _⟩ => C.qV (Sum.inl (C.S₁.dst x))
  | Sum.inr y => C.qV (Sum.inr (C.S₂.dst y))
private theorem CollarGlueCtx.srcRaw_rev (C : CollarGlueCtx m₁ m₂ n) (e : C.ERaw) :
    C.srcRaw (C.revRaw e) = C.dstRaw e := by
  rcases e with ⟨x, _, _⟩ | y <;> simp [CollarGlueCtx.revRaw,
    CollarGlueCtx.srcRaw, CollarGlueCtx.dstRaw, C.S₁.src_rev, C.S₂.src_rev]
private noncomputable def CollarGlueCtx.embed₁ (C : CollarGlueCtx m₁ m₂ n) (x : Fin C.S₁.numEdges)
    (hxrev : C.S₁.rev x ∉ C.S₁.bdry (Fin.last m₁)) : C.ERaw :=
  if hmem : x ∈ C.S₁.bdry (Fin.last m₁) then
    Sum.inr (C.S₂.rev (C.e₂ (Classical.choose (C.ex₁ x hmem))))
  else Sum.inl ⟨x, hmem, hxrev⟩
private theorem CollarGlueCtx.srcRaw_embed₁ (C : CollarGlueCtx m₁ m₂ n) (x : Fin C.S₁.numEdges)
    (hxrev : C.S₁.rev x ∉ C.S₁.bdry (Fin.last m₁)) :
    C.srcRaw (C.embed₁ x hxrev) = C.qV (Sum.inl (C.S₁.src x)) := by
  dsimp only [CollarGlueCtx.embed₁]; by_cases hmem : x ∈ C.S₁.bdry (Fin.last m₁)
  · rw [dite_eq_left hmem]; set j := Classical.choose (C.ex₁ x hmem)
    have hj : C.e₁ j = x := Classical.choose_spec (C.ex₁ x hmem)
    dsimp only [CollarGlueCtx.srcRaw]; rw [C.S₂.src_rev, ← C.qV_src_dst j, hj]
  · rw [dite_eq_right hmem]; rfl
private theorem CollarGlueCtx.dstRaw_embed₁ (C : CollarGlueCtx m₁ m₂ n) (x : Fin C.S₁.numEdges)
    (hxrev : C.S₁.rev x ∉ C.S₁.bdry (Fin.last m₁)) :
    C.dstRaw (C.embed₁ x hxrev) = C.qV (Sum.inl (C.S₁.dst x)) := by
  dsimp only [CollarGlueCtx.embed₁]; by_cases hmem : x ∈ C.S₁.bdry (Fin.last m₁)
  · rw [dite_eq_left hmem]; set j := Classical.choose (C.ex₁ x hmem)
    have hj : C.e₁ j = x := Classical.choose_spec (C.ex₁ x hmem)
    dsimp only [CollarGlueCtx.dstRaw]; rw [C.S₂.dst_rev, ← C.qV_dst_src j, hj]
  · rw [dite_eq_right hmem]; rfl
private noncomputable def CollarGlueCtx.bdryGlue (C : CollarGlueCtx m₁ m₂ n) :
    Fin (m₁ + m₂) → List (Fin (Fintype.card C.ERaw)) :=
  Fin.addCases
    (fun i₁ ↦ (C.S₁.bdry i₁.castSucc).pmap
      (fun x hx ↦ C.equivE (Sum.inl ⟨x, not_mem_other_bdry C.S₁ (Fin.castSucc_ne_last i₁) hx,
        C.hdisj₁ i₁ x hx⟩))
      (fun _ hx ↦ hx))
    (fun i₂ ↦ (C.S₂.bdry (Fin.natAdd 1 i₂)).map (fun y ↦ C.equivE (Sum.inr y)))
private noncomputable def CollarGlueCtx.triGlue (C : CollarGlueCtx m₁ m₂ n) :
    Fin (C.S₁.numTris + C.S₂.numTris) → Fin 3 → Fin (Fintype.card C.ERaw) :=
  Fin.addCases
    (fun t₁ k ↦ C.equivE (C.embed₁ (C.S₁.tri t₁ k) (tri_rev_not_mem_bdry C.S₁ (Fin.last m₁) t₁ k)))
    (fun t₂ k ↦ C.equivE (Sum.inr (C.S₂.tri t₂ k)))
end CollarCtx

private theorem CollarGlueCtx.oriented_edge_count {m₁ m₂ n : ℕ} (C : CollarGlueCtx m₁ m₂ n)
    (e : Fin (Fintype.card C.ERaw)) :
    (∑ t : Fin (C.S₁.numTris + C.S₂.numTris), ∑ k : Fin 3,
      if C.triGlue t k = e then 1 else 0) +
    (∑ i : Fin (m₁ + m₂),
      ((C.bdryGlue i).map (fun e' ↦ C.equivE (C.revRaw (C.equivE.symm e')))).count e) = 1 := by
  classical
  rw [Fin.sum_univ_add, Fin.sum_univ_add]
  rcases hEr : C.equivE.symm e with ⟨x, hx0, hxrev0⟩ | y
  · have he : e = C.equivE (Sum.inl ⟨x, hx0, hxrev0⟩) := by rw [← hEr, Equiv.apply_symm_apply]
    subst he
    have ht1 : (∑ t₁ : Fin C.S₁.numTris, ∑ k : Fin 3,
        if C.triGlue (Fin.castAdd C.S₂.numTris t₁) k = C.equivE (Sum.inl ⟨x, hx0, hxrev0⟩)
        then 1 else 0) =
        ∑ t₁ : Fin C.S₁.numTris, ∑ k : Fin 3, if C.S₁.tri t₁ k = x then 1 else 0 :=
      Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        simp only [CollarGlueCtx.triGlue, Fin.addCases_left, C.equivE.injective.eq_iff]
        congr 1; refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · dsimp only [CollarGlueCtx.embed₁] at h; split_ifs at h with hmem
          exact congrArg Subtype.val (Sum.inl.inj h)
        · dsimp only [CollarGlueCtx.embed₁]; rw [dite_eq_right (h ▸ hx0)]; congr 2
    have ht2 : (∑ t₂ : Fin C.S₂.numTris, ∑ k : Fin 3,
        if C.triGlue (Fin.natAdd C.S₁.numTris t₂) k = C.equivE (Sum.inl ⟨x, hx0, hxrev0⟩)
        then 1 else 0) = 0 := Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
      simp [CollarGlueCtx.triGlue, Fin.addCases_right, C.equivE.injective.eq_iff]
    have hb1 : (∑ i₁ : Fin m₁, ((C.bdryGlue (Fin.castAdd m₂ i₁)).map
        (fun e' ↦ C.equivE (C.revRaw (C.equivE.symm e')))).count
          (C.equivE (Sum.inl ⟨x, hx0, hxrev0⟩))) =
        ∑ i₁ : Fin m₁, ((C.S₁.bdry i₁.castSucc).map C.S₁.rev).count x :=
      Finset.sum_congr rfl fun i₁ _ ↦ by
        simp only [CollarGlueCtx.bdryGlue, Fin.addCases_left, List.map_pmap,
          Equiv.symm_apply_apply, count_map_rev]
        refine count_pmap_eq_count (C.S₁.bdry i₁.castSucc) (fun _ hx ↦ hx)
          (fun z hz ↦ C.equivE (C.revRaw (Sum.inl ⟨z,
            not_mem_other_bdry C.S₁ (Fin.castSucc_ne_last i₁) hz, C.hdisj₁ i₁ z hz⟩)))
          (C.equivE (Sum.inl ⟨x, hx0, hxrev0⟩)) (C.S₁.rev x) fun z _ _ ↦ ?_
        rw [C.equivE.injective.eq_iff]; dsimp only [CollarGlueCtx.revRaw]
        exact ⟨fun h ↦ by
            have hv := congrArg Subtype.val (Sum.inl.inj h); dsimp at hv; rw [← C.S₁.rev_rev z, hv],
          fun h ↦ congrArg Sum.inl (Subtype.ext (by dsimp; rw [h, C.S₁.rev_rev]))⟩
    have hb2 : (∑ i₂ : Fin m₂, ((C.bdryGlue (Fin.natAdd m₁ i₂)).map
        (fun e' ↦ C.equivE (C.revRaw (C.equivE.symm e')))).count
          (C.equivE (Sum.inl ⟨x, hx0, hxrev0⟩))) = 0 :=
      Finset.sum_eq_zero fun i₂ _ ↦ List.count_eq_zero.mpr fun h ↦ by
        rcases List.mem_map.mp h with ⟨_, he', hEq⟩
        simp only [CollarGlueCtx.bdryGlue, Fin.addCases_right, List.mem_map] at he'
        rcases he' with ⟨y, _, rfl⟩
        simp only [Equiv.symm_apply_apply, C.equivE.injective.eq_iff] at hEq; cases hEq
    have hlast : ((C.S₁.bdry (Fin.last m₁)).map C.S₁.rev).count x = 0 :=
      List.count_eq_zero.mpr fun h ↦ by
        rcases List.mem_map.mp h with ⟨z, hz, rfl⟩; exact hxrev0 (by rwa [C.S₁.rev_rev])
    have htot := C.S₁.oriented_edge_count x; rw [Fin.sum_univ_castSucc] at htot; omega
  · have he : e = C.equivE (Sum.inr y) := by rw [← hEr, Equiv.apply_symm_apply]
    subst he
    have ht2 : (∑ t₂ : Fin C.S₂.numTris, ∑ k : Fin 3,
        if C.triGlue (Fin.natAdd C.S₁.numTris t₂) k = C.equivE (Sum.inr y) then 1 else 0) =
        ∑ t₂ : Fin C.S₂.numTris, ∑ k : Fin 3, if C.S₂.tri t₂ k = y then 1 else 0 :=
      Finset.sum_congr rfl fun t₂ _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        simp [CollarGlueCtx.triGlue, Fin.addCases_right, C.equivE.injective.eq_iff]
    have hb1 : (∑ i₁ : Fin m₁, ((C.bdryGlue (Fin.castAdd m₂ i₁)).map
        (fun e' ↦ C.equivE (C.revRaw (C.equivE.symm e')))).count (C.equivE (Sum.inr y))) = 0 :=
      Finset.sum_eq_zero fun i₁ _ ↦ List.count_eq_zero.mpr fun h ↦ by
        rcases List.mem_map.mp h with ⟨_, he', hEq⟩
        simp only [CollarGlueCtx.bdryGlue, Fin.addCases_left, List.mem_pmap] at he'
        rcases he' with ⟨z, hz, rfl⟩
        simp only [Equiv.symm_apply_apply, C.equivE.injective.eq_iff] at hEq; cases hEq
    have hb2 : (∑ i₂ : Fin m₂, ((C.bdryGlue (Fin.natAdd m₁ i₂)).map
        (fun e' ↦ C.equivE (C.revRaw (C.equivE.symm e')))).count (C.equivE (Sum.inr y))) =
        ∑ i₂ : Fin m₂, ((C.S₂.bdry (Fin.natAdd 1 i₂)).map C.S₂.rev).count y :=
      Finset.sum_congr rfl fun i₂ _ ↦ by
        simp only [CollarGlueCtx.bdryGlue, Fin.addCases_right, List.map_map,
          Function.comp_def, Equiv.symm_apply_apply, CollarGlueCtx.revRaw]
        have hcomp : (fun x ↦ C.equivE (Sum.inr (C.S₂.rev x))) =
            ((fun z ↦ C.equivE (Sum.inr z)) ∘ C.S₂.rev) := rfl
        rw [hcomp, ← List.map_map]
        exact List.count_map_of_injective _ _ (C.equivE.injective.comp Sum.inr_injective) y
    by_cases hrev2 : C.S₂.rev y ∈ C.S₂.bdry 0
    · set j := Classical.choose (C.ex₂ (C.S₂.rev y) hrev2)
      have hj : C.e₂ j = C.S₂.rev y := Classical.choose_spec (C.ex₂ (C.S₂.rev y) hrev2)
      have hy_eq : C.S₂.rev (C.e₂ j) = y := by rw [hj, C.S₂.rev_rev]
      have ht1 : (∑ t₁ : Fin C.S₁.numTris, ∑ k : Fin 3,
          if C.triGlue (Fin.castAdd C.S₂.numTris t₁) k = C.equivE (Sum.inr y) then 1 else 0) =
          ∑ t₁ : Fin C.S₁.numTris, ∑ k : Fin 3, if C.S₁.tri t₁ k = C.e₁ j then 1 else 0 :=
        Finset.sum_congr rfl fun t₁ _ ↦ Finset.sum_congr rfl fun k _ ↦ by
          simp only [CollarGlueCtx.triGlue, Fin.addCases_left, C.equivE.injective.eq_iff]
          congr 1; refine propext ⟨fun h ↦ ?_, fun h ↦ ?_⟩
          · dsimp only [CollarGlueCtx.embed₁] at h; split_ifs at h with hmem
            have hj_eq : Classical.choose (C.ex₁ (C.S₁.tri t₁ k) hmem) = j :=
              C.e₂_inj ((Function.Involutive.injective C.S₂.rev_rev)
                ((Sum.inr.inj h).trans hy_eq.symm))
            rw [← hj_eq, Classical.choose_spec (C.ex₁ (C.S₁.tri t₁ k) hmem)]
          · dsimp only [CollarGlueCtx.embed₁]; rw [dite_eq_left (h ▸ C.e₁_mem j)]
            have hj_eq : Classical.choose (C.ex₁ (C.S₁.tri t₁ k) (h ▸ C.e₁_mem j)) = j :=
              C.e₁_inj ((Classical.choose_spec (C.ex₁ (C.S₁.tri t₁ k) (h ▸ C.e₁_mem j))).trans h)
            rw [hj_eq, hy_eq]
      have hlast₁ : ((C.S₁.bdry (Fin.last m₁)).map C.S₁.rev).count (C.e₁ j) = 0 :=
        List.count_eq_zero.mpr fun h ↦ by
          rcases List.mem_map.mp h with ⟨z, hz, hEq⟩
          exact C.hsimple₁ z hz (by rw [hEq]; exact C.e₁_mem j)
      have hb1_other : (∑ i₁ : Fin m₁, ((C.S₁.bdry i₁.castSucc).map C.S₁.rev).count (C.e₁ j)) =
          0 := Finset.sum_eq_zero fun i₁ _ ↦ List.count_eq_zero.mpr fun h ↦ by
        rcases List.mem_map.mp h with ⟨z, hz, hEq⟩
        exact C.hdisj₁ i₁ z hz (by rw [hEq]; exact C.e₁_mem j)
      have htot₁ := C.S₁.oriented_edge_count (C.e₁ j); rw [Fin.sum_univ_castSucc] at htot₁
      have hbdry0_pos : 1 ≤ ((C.S₂.bdry 0).map C.S₂.rev).count y :=
        List.count_pos_iff.mpr (List.mem_map.mpr ⟨C.e₂ j, C.e₂_mem j, hy_eq⟩)
      have htot₂ := C.S₂.oriented_edge_count y
      rw [Fin.sum_univ_add, Fin.sum_univ_one, (Fin.ext rfl : Fin.castAdd m₂ (0 : Fin 1) = 0)]
        at htot₂; omega
    · have ht1 : (∑ t₁ : Fin C.S₁.numTris, ∑ k : Fin 3,
          if C.triGlue (Fin.castAdd C.S₂.numTris t₁) k = C.equivE (Sum.inr y) then 1 else 0) = 0 :=
        Finset.sum_eq_zero fun t₁ _ ↦ Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun h ↦ by
          rw [CollarGlueCtx.triGlue, Fin.addCases_left, C.equivE.injective.eq_iff] at h
          dsimp only [CollarGlueCtx.embed₁] at h; split_ifs at h with hmem
          have hy_eq : C.S₂.rev (C.e₂ (Classical.choose (C.ex₁ (C.S₁.tri t₁ k) hmem))) = y :=
            Sum.inr.inj h
          exact hrev2 (by rw [← hy_eq, C.S₂.rev_rev]; exact C.e₂_mem _)
      have hbdry0_zero : ((C.S₂.bdry 0).map C.S₂.rev).count y = 0 :=
        List.count_eq_zero.mpr fun h ↦ by
          rcases List.mem_map.mp h with ⟨z, hz, rfl⟩; exact hrev2 (by rwa [C.S₂.rev_rev])
      have htot₂ := C.S₂.oriented_edge_count y
      rw [Fin.sum_univ_add, Fin.sum_univ_one, (Fin.ext rfl : Fin.castAdd m₂ (0 : Fin 1) = 0)]
        at htot₂; omega

private theorem CollarGlueCtx.bdryGlue_closed {m₁ m₂ n : ℕ} (C : CollarGlueCtx m₁ m₂ n) :
    ∀ (i : Fin (m₁ + m₂)) (j : Fin (C.bdryGlue i).length),
      C.dstRaw (C.equivE.symm (C.bdryGlue i)[j]) =
        C.srcRaw (C.equivE.symm (C.bdryGlue i)[nextIdx j]) :=
  Fin.addCases
    (fun i₁ j ↦ by
      have hlen : (C.bdryGlue (Fin.castAdd m₂ i₁)).length = (C.S₁.bdry i₁.castSucc).length := by
        simp [CollarGlueCtx.bdryGlue]
      have hj : j.1 < (C.S₁.bdry i₁.castSucc).length := hlen ▸ j.2
      have hbdry_i : C.bdryGlue (Fin.castAdd m₂ i₁) = (C.S₁.bdry i₁.castSucc).pmap
          (fun x hx ↦ C.equivE (Sum.inl ⟨x, not_mem_other_bdry C.S₁ (Fin.castSucc_ne_last i₁) hx,
            C.hdisj₁ i₁ x hx⟩)) (fun _ hx ↦ hx) := Fin.addCases_left i₁
      have he0 : (C.bdryGlue (Fin.castAdd m₂ i₁))[j] = (C.bdryGlue (Fin.castAdd m₂ i₁))[
          hlen.symm ▸ (⟨j.1, hj⟩ : Fin (C.S₁.bdry i₁.castSucc).length)] := by
        simp only [Fin.getElem_fin, fin_cast_val]
      have he1 : (C.bdryGlue (Fin.castAdd m₂ i₁))[nextIdx j] =
          (C.bdryGlue (Fin.castAdd m₂ i₁))[hlen.symm ▸ nextIdx ⟨j.1, hj⟩] := by
        simp only [Fin.getElem_fin, fin_cast_val, nextIdx_val, hlen]
      rw [he0, he1, getElem_pmap_of_eq hbdry_i rfl hlen ⟨j.1, hj⟩,
        getElem_pmap_of_eq hbdry_i rfl hlen (nextIdx ⟨j.1, hj⟩),
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact congrArg (fun u ↦ C.qV (Sum.inl u)) (C.S₁.bdry_closed i₁.castSucc ⟨j.1, hj⟩))
    (fun i₂ j ↦ by
      have hlen : (C.bdryGlue (Fin.natAdd m₁ i₂)).length =
          (C.S₂.bdry (Fin.natAdd 1 i₂)).length := by simp [CollarGlueCtx.bdryGlue]
      have hj : j.1 < (C.S₂.bdry (Fin.natAdd 1 i₂)).length := hlen ▸ j.2
      have hbdry_i : C.bdryGlue (Fin.natAdd m₁ i₂) =
          (C.S₂.bdry (Fin.natAdd 1 i₂)).map (fun y ↦ C.equivE (Sum.inr y)) := Fin.addCases_right i₂
      have he0 : (C.bdryGlue (Fin.natAdd m₁ i₂))[j] =
          C.equivE (Sum.inr (C.S₂.bdry (Fin.natAdd 1 i₂))[j.1]) := by
        simp only [Fin.getElem_fin]; rw [List.getElem_of_eq hbdry_i, List.getElem_map]
      have he1 : (C.bdryGlue (Fin.natAdd m₁ i₂))[nextIdx j] =
          C.equivE (Sum.inr (C.S₂.bdry (Fin.natAdd 1 i₂))[(nextIdx ⟨j.1, hj⟩).1]) := by
        simp only [Fin.getElem_fin]; rw [List.getElem_of_eq hbdry_i, List.getElem_map]
        congr 2; simp only [nextIdx_val, hlen]
      rw [he0, he1, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      exact congrArg (fun u ↦ C.qV (Sum.inr u)) (C.S₂.bdry_closed (Fin.natAdd 1 i₂) ⟨j.1, hj⟩))

private theorem CollarGlueCtx.unit_edge {m₁ m₂ n : ℕ} (C : CollarGlueCtx m₁ m₂ n)
    (hunit₁ : ∀ e : Fin C.S₁.numEdges, dist (C.v₁ (C.S₁.src e)) (C.v₁ (C.S₁.dst e)) = 1)
    (hunit₂ : ∀ e : Fin C.S₂.numEdges, dist (C.v₂ (C.S₂.src e)) (C.v₂ (C.S₂.dst e)) = 1)
    (e : Fin (Fintype.card C.ERaw)) :
    dist (C.vGlue (C.srcRaw (C.equivE.symm e))) (C.vGlue (C.dstRaw (C.equivE.symm e))) = 1 := by
  rcases hEr : C.equivE.symm e with ⟨x, _, _⟩ | y
  · simp only [CollarGlueCtx.srcRaw, CollarGlueCtx.dstRaw, C.vGlue_qV_inl]; exact hunit₁ x
  · simp only [CollarGlueCtx.srcRaw, CollarGlueCtx.dstRaw, C.vGlue_qV_inr]; exact hunit₂ y

private theorem CollarGlueCtx.bdry_pmap_align {m₁ m₂ n : ℕ} (C : CollarGlueCtx m₁ m₂ n)
    {α : Type*} {P : α → Prop} {l : List α} {hl : ∀ z ∈ l, P z}
    {f : ∀ z, P z → Fin (Fintype.card C.ERaw)} {i : Fin (m₁ + m₂)}
    (hbdry_i : C.bdryGlue i = l.pmap f hl)
    (v₀ : α → E3) (hv₀ : ∀ z (hz : P z), C.vGlue (C.srcRaw (C.equivE.symm (f z hz))) = v₀ z)
    {n₀ n' : ℕ} (hL : n' = n₀) {γ₀ : IntegralCurve n₀} {γ' : IntegralCurve n'}
    (huc : ∀ k : Fin n', γ'.vertex k = γ₀.vertex (hL ▸ k)) (hlen : l.length = n₀) (rev : Bool)
    (hv : ∀ j : Fin n₀,
      v₀ (l[(hlen.symm ▸ j : Fin l.length)]) = (if rev then γ₀.reverse else γ₀).vertex j) :
    ∃ (hlen' : (C.bdryGlue i).length = n') (rev' : Bool),
      ∀ j : Fin n', C.vGlue (C.srcRaw (C.equivE.symm ((C.bdryGlue i)[hlen'.symm ▸ j]))) =
        (if rev' then γ'.reverse else γ').vertex j := by
  have hlen' : (C.bdryGlue i).length = n' := by rw [hbdry_i, List.length_pmap, hlen, hL]
  refine ⟨hlen', rev, fun j ↦ ?_⟩
  rw [getElem_pmap_of_eq hbdry_i (hlen.trans hL.symm) hlen' j, hv₀]
  have hbdry_eq : l[((hlen.trans hL.symm).symm ▸ j : Fin l.length)] =
      l[(hlen.symm ▸ (hL ▸ j) : Fin l.length)] :=
    congrArg (fun idx : Fin l.length ↦ l[idx]) (Fin.ext (by simp [fin_cast_val]))
  rw [hbdry_eq, hv (hL ▸ j)]; cases rev
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact (huc j).symm
  · simp only [↓reduceIte, IntegralCurve.reverse_vertex]; rw [huc (revIdx j)]
    exact congrArg γ₀.vertex (Fin.ext (by simp [revIdx_val, fin_cast_val, hL]))

private theorem CollarGlueCtx.bdry_left {m₁ m₂ n : ℕ} (C : CollarGlueCtx m₁ m₂ n)
    {L₁ : Fin m₁ → ℕ} {L₂ : Fin m₂ → ℕ}
    {γ₁ : ∀ i : Fin m₁, IntegralCurve (L₁ i)} {γ₂ : ∀ i : Fin m₂, IntegralCurve (L₂ i)}
    (hbdry₁ : ∀ i : Fin m₁, ∃ (hlen : (C.S₁.bdry i.castSucc).length = L₁ i) (rev : Bool),
      ∀ j : Fin (L₁ i), C.v₁ (C.S₁.src ((C.S₁.bdry i.castSucc)[hlen.symm ▸ j])) =
        (if rev then (γ₁ i).reverse else γ₁ i).vertex j)
    {i : Fin (m₁ + m₂)} (hi : i.1 < m₁) :
    ∃ (hlen : (C.bdryGlue i).length = unionLengths L₁ L₂ i) (rev : Bool),
      ∀ j : Fin (unionLengths L₁ L₂ i),
        C.vGlue (C.srcRaw (C.equivE.symm ((C.bdryGlue i)[hlen.symm ▸ j]))) =
          (if rev then (unionCurves γ₁ γ₂ i).reverse else unionCurves γ₁ γ₂ i).vertex j := by
  let i₁ : Fin m₁ := ⟨i.1, hi⟩; obtain ⟨hlen, rev, hv⟩ := hbdry₁ i₁
  have hbdry_i : C.bdryGlue i = (C.S₁.bdry i₁.castSucc).pmap
      (fun x hx ↦ C.equivE (Sum.inl ⟨x, not_mem_other_bdry C.S₁ (Fin.castSucc_ne_last i₁) hx,
        C.hdisj₁ i₁ x hx⟩)) (fun _ hx ↦ hx) := by
    rw [(Fin.ext rfl : i = Fin.castAdd m₂ i₁)]; exact Fin.addCases_left i₁
  exact C.bdry_pmap_align hbdry_i (fun x ↦ C.v₁ (C.S₁.src x))
    (fun x _ ↦ by rw [Equiv.symm_apply_apply]; simp [CollarGlueCtx.srcRaw, C.vGlue_qV_inl])
    (unionLengths_left L₁ L₂ i hi) (unionCurves_vertex_left γ₁ γ₂ i hi) hlen rev hv

private theorem CollarGlueCtx.bdry_right {m₁ m₂ n : ℕ} (C : CollarGlueCtx m₁ m₂ n)
    {L₁ : Fin m₁ → ℕ} {L₂ : Fin m₂ → ℕ}
    {γ₁ : ∀ i : Fin m₁, IntegralCurve (L₁ i)} {γ₂ : ∀ i : Fin m₂, IntegralCurve (L₂ i)}
    (hbdry₂ : ∀ i : Fin m₂, ∃ (hlen : (C.S₂.bdry (Fin.natAdd 1 i)).length = L₂ i) (rev : Bool),
      ∀ j : Fin (L₂ i), C.v₂ (C.S₂.src ((C.S₂.bdry (Fin.natAdd 1 i))[hlen.symm ▸ j])) =
        (if rev then (γ₂ i).reverse else γ₂ i).vertex j)
    {i : Fin (m₁ + m₂)} (hi : ¬ i.1 < m₁) :
    ∃ (hlen : (C.bdryGlue i).length = unionLengths L₁ L₂ i) (rev : Bool),
      ∀ j : Fin (unionLengths L₁ L₂ i),
        C.vGlue (C.srcRaw (C.equivE.symm ((C.bdryGlue i)[hlen.symm ▸ j]))) =
          (if rev then (unionCurves γ₁ γ₂ i).reverse else unionCurves γ₁ γ₂ i).vertex j := by
  let i₂ : Fin m₂ := ⟨i.1 - m₁, by omega⟩; obtain ⟨hlen, rev, hv⟩ := hbdry₂ i₂
  have hbdry_i : C.bdryGlue i = (C.S₂.bdry (Fin.natAdd 1 i₂)).pmap
      (fun y _ ↦ C.equivE (Sum.inr y)) (fun _ _ ↦ trivial) := by
    rw [(Fin.ext (by dsimp [i₂]; omega) : i = Fin.natAdd m₁ i₂)]
    dsimp only [CollarGlueCtx.bdryGlue]; rw [Fin.addCases_right i₂, List.pmap_eq_map]
  exact C.bdry_pmap_align hbdry_i (fun y ↦ C.v₂ (C.S₂.src y))
    (fun y _ ↦ by rw [Equiv.symm_apply_apply]; simp [CollarGlueCtx.srcRaw, C.vGlue_qV_inr])
    (unionLengths_right L₁ L₂ i hi) (unionCurves_vertex_right γ₁ γ₂ i hi) hlen rev hv

theorem glue_with_collar {m₁ m₂ n : ℕ} {L₁ : Fin m₁ → ℕ} {L₂ : Fin m₂ → ℕ}
    {γ₁ : ∀ i : Fin m₁, IntegralCurve (L₁ i)} {γ₂ : ∀ i : Fin m₂, IntegralCurve (L₂ i)}
    {η : IntegralCurve n}
    (S₁ : OrientedGraphSurface (m₁ + 1)) (v₁ : Fin S₁.numVerts → E3)
    (hunit₁ : ∀ e : Fin S₁.numEdges, dist (v₁ (S₁.src e)) (v₁ (S₁.dst e)) = 1)
    (hbdry₁_last : ∃ hlen₁ : (S₁.bdry (Fin.last m₁)).length = n,
      ∀ j : Fin n, v₁ (S₁.src ((S₁.bdry (Fin.last m₁))[hlen₁.symm ▸ j])) = η.reverse.vertex j)
    (hsimple₁ : ∀ e ∈ S₁.bdry (Fin.last m₁), S₁.rev e ∉ S₁.bdry (Fin.last m₁))
    (hdisj₁ : ∀ (i₁ : Fin m₁) (x : Fin S₁.numEdges),
      x ∈ S₁.bdry i₁.castSucc → S₁.rev x ∉ S₁.bdry (Fin.last m₁))
    (hbdry₁_rest : ∀ i : Fin m₁, ∃ (hlen : (S₁.bdry i.castSucc).length = L₁ i) (rev : Bool),
      ∀ j : Fin (L₁ i), v₁ (S₁.src ((S₁.bdry i.castSucc)[hlen.symm ▸ j])) =
        (if rev then (γ₁ i).reverse else γ₁ i).vertex j)
    (h₂ : HasOrientableDome (m := 1 + m₂)
      (L := unionLengths (fun _ : Fin 1 ↦ n) L₂) (unionCurves (fun _ : Fin 1 ↦ η) γ₂)) :
    ∃ (S : OrientedGraphSurface (m₁ + m₂)) (v : Fin S.numVerts → E3),
      (∀ e : Fin S.numEdges, dist (v (S.src e)) (v (S.dst e)) = 1) ∧
      (∀ i : Fin (m₁ + m₂), ∃ (hlen : (S.bdry i).length = unionLengths L₁ L₂ i) (rev : Bool),
        ∀ j : Fin (unionLengths L₁ L₂ i),
          v (S.src ((S.bdry i)[hlen.symm ▸ j])) =
            (if rev then (unionCurves γ₁ γ₂ i).reverse else unionCurves γ₁ γ₂ i).vertex j) ∧
      (∀ (i₁ : Fin m₁), (∀ e ∈ S₁.bdry i₁.castSucc, S₁.rev e ∉ S₁.bdry i₁.castSucc) →
        ∀ (e : Fin S.numEdges), e ∈ S.bdry (Fin.castAdd m₂ i₁) →
          S.rev e ∉ S.bdry (Fin.castAdd m₂ i₁)) ∧
      (m₁ = 1 → ∀ (i : Fin (m₁ + m₂)) (i₁ : Fin m₁) (e : Fin S.numEdges),
        i ≠ Fin.castAdd m₂ i₁ → e ∈ S.bdry i → S.rev e ∉ S.bdry (Fin.castAdd m₂ i₁)) := by
  obtain ⟨hlen₁, hv₁_η⟩ := hbdry₁_last
  obtain ⟨S₂, v₂, hunit₂, ⟨hlen₂, hv₂_η⟩, hbdry₂_rest⟩ := align_right_dome h₂
  let C : CollarGlueCtx m₁ m₂ n :=
    { S₁ := S₁, v₁ := v₁, S₂ := S₂, v₂ := v₂, hlen₁ := hlen₁, hlen₂ := hlen₂,
      hsimple₁ := hsimple₁, hdisj₁ := hdisj₁
      hv_src_dst := fun j ↦ by
        have hnext : nextIdx (hlen₂.symm ▸ prevIdx (revIdx j)) = hlen₂.symm ▸ revIdx j :=
          Fin.ext (by simp only [nextIdx_val, fin_cast_val, hlen₂]
                      exact congrArg Fin.val (nextIdx_prevIdx (revIdx j)))
        have hbdry_eq : (S₂.bdry 0)[nextIdx (hlen₂.symm ▸ prevIdx (revIdx j))] =
            (S₂.bdry 0)[hlen₂.symm ▸ revIdx j] :=
          congrArg (fun k : Fin (S₂.bdry 0).length ↦ (S₂.bdry 0)[k]) hnext
        rw [S₂.bdry_closed 0 (hlen₂.symm ▸ prevIdx (revIdx j)), hbdry_eq, hv₂_η (revIdx j),
          hv₁_η j, IntegralCurve.reverse_vertex]
      hv_dst_src := fun j ↦ by
        have hnext : nextIdx (hlen₁.symm ▸ j) = hlen₁.symm ▸ nextIdx j :=
          Fin.ext (by simp [nextIdx_val, fin_cast_val, hlen₁])
        have hbdry_eq : (S₁.bdry (Fin.last m₁))[nextIdx (hlen₁.symm ▸ j)] =
            (S₁.bdry (Fin.last m₁))[hlen₁.symm ▸ nextIdx j] :=
          congrArg (fun k : Fin (S₁.bdry (Fin.last m₁)).length ↦ (S₁.bdry (Fin.last m₁))[k]) hnext
        rw [S₁.bdry_closed (Fin.last m₁) (hlen₁.symm ▸ j), hbdry_eq, hv₁_η (nextIdx j),
          hv₂_η (prevIdx (revIdx j)), IntegralCurve.reverse_vertex, revIdx_nextIdx] }
  let SGlue : OrientedGraphSurface (m₁ + m₂) :=
    { numVerts := C.numVerts, numEdges := Fintype.card C.ERaw,
      rev := fun e ↦ C.equivE (C.revRaw (C.equivE.symm e)),
      rev_rev := fun e ↦ by simp [C.revRaw_rev],
      rev_ne := fun e h ↦ C.revRaw_ne _ (C.equivE.symm_apply_eq.mpr h.symm).symm,
      src := fun e ↦ C.srcRaw (C.equivE.symm e), dst := fun e ↦ C.dstRaw (C.equivE.symm e),
      src_rev := fun e ↦ by simp [C.srcRaw_rev],
      numTris := C.S₁.numTris + C.S₂.numTris, tri := C.triGlue,
      tri_closed := Fin.addCases
        (fun t₁ k ↦ by
          simp only [CollarGlueCtx.triGlue, Fin.addCases_left, Equiv.symm_apply_apply,
            C.srcRaw_embed₁, C.dstRaw_embed₁, C.S₁.tri_closed])
        (fun t₂ k ↦ by simp [CollarGlueCtx.triGlue, CollarGlueCtx.srcRaw,
          CollarGlueCtx.dstRaw, C.S₂.tri_closed]),
      bdry := C.bdryGlue,
      bdry_nonempty := Fin.addCases
        (fun i₁ ↦ by simpa [CollarGlueCtx.bdryGlue] using C.S₁.bdry_nonempty i₁.castSucc)
        (fun i₂ ↦ by simpa [CollarGlueCtx.bdryGlue] using C.S₂.bdry_nonempty (Fin.natAdd 1 i₂)),
      bdry_closed := C.bdryGlue_closed, oriented_edge_count := C.oriented_edge_count }
  have hbdry_cast : ∀ i₁ : Fin m₁, SGlue.bdry (Fin.castAdd m₂ i₁) = (C.S₁.bdry i₁.castSucc).pmap
      (fun x hx ↦ C.equivE (Sum.inl ⟨x, not_mem_other_bdry C.S₁ (Fin.castSucc_ne_last i₁) hx,
        C.hdisj₁ i₁ x hx⟩)) (fun _ hx ↦ hx) :=
    fun i₁ ↦ by dsimp only [SGlue, CollarGlueCtx.bdryGlue]; exact Fin.addCases_left i₁
  refine ⟨SGlue, C.vGlue, C.unit_edge hunit₁ hunit₂, fun i ↦ ?_, fun i₁ hsim e he hrev ↦ ?_,
    fun hm₁ i i₁ e hne he hrev ↦ ?_⟩
  · by_cases hi : i.1 < m₁; · exact C.bdry_left hbdry₁_rest hi
    · exact C.bdry_right hbdry₂_rest hi
  · rw [hbdry_cast i₁, List.mem_pmap] at he hrev
    rcases he with ⟨x₁, hx₁, rfl⟩; rcases hrev with ⟨x₂, hx₂, hEq⟩
    dsimp only [SGlue] at hEq; rw [Equiv.symm_apply_apply, C.equivE.injective.eq_iff] at hEq
    have hx_eq : C.S₁.rev x₁ = x₂ := (congrArg Subtype.val (Sum.inl.inj hEq)).symm
    exact hsim x₁ hx₁ (hx_eq.symm ▸ hx₂)
  · rw [hbdry_cast i₁, List.mem_pmap] at hrev; rcases hrev with ⟨x₂, hx₂, hEq⟩
    by_cases hi : i.1 < m₁
    · have hsub : Subsingleton (Fin m₁) := hm₁ ▸ inferInstanceAs (Subsingleton (Fin 1))
      have heq_i₁ : (⟨i.1, hi⟩ : Fin m₁) = i₁ := @Subsingleton.elim _ hsub _ _
      have hval : i.1 = (Fin.castAdd m₂ i₁).1 := (congrArg Fin.val heq_i₁ : i.1 = i₁.1)
      exact absurd (Fin.ext hval : i = Fin.castAdd m₂ i₁) hne
    · let i₂ : Fin m₂ := ⟨i.1 - m₁, by omega⟩
      rw [(Fin.ext (by dsimp [i₂]; omega) : i = Fin.natAdd m₁ i₂)] at he
      have hbdry_nat : SGlue.bdry (Fin.natAdd m₁ i₂) =
          (C.S₂.bdry (Fin.natAdd 1 i₂)).map (fun y ↦ C.equivE (Sum.inr y)) := by
        dsimp only [SGlue, CollarGlueCtx.bdryGlue]; exact Fin.addCases_right i₂
      rw [hbdry_nat, List.mem_map] at he; rcases he with ⟨y₁, _, rfl⟩
      dsimp only [SGlue] at hEq; rw [Equiv.symm_apply_apply, C.equivE.injective.eq_iff] at hEq
      cases hEq

theorem bdry_reindex_eq {m n : ℕ} (S : OrientedGraphSurface m)
    (v : Fin S.numVerts → E3) {i₁ i₂ : Fin m} (hi : i₁ = i₂) {γ : IntegralCurve n}
    (h : ∃ (hlen : (S.bdry i₂).length = n) (rev : Bool),
      ∀ j : Fin n, v (S.src ((S.bdry i₂)[hlen.symm ▸ j])) =
        (if rev then γ.reverse else γ).vertex j) :
    ∃ (hlen : (S.bdry i₁).length = n) (rev : Bool),
      ∀ j : Fin n, v (S.src ((S.bdry i₁)[hlen.symm ▸ j])) =
        (if rev then γ.reverse else γ).vertex j := by subst hi; exact h

end GluingAndTransitivity

end Papers.arxiv_2408_02517
