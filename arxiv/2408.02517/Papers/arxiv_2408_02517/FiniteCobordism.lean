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
public import Papers.arxiv_2408_02517.PentagonCobordism

/-!
# Finite Rhombus Cobordism for Integral Curves

This module completes Section 2 and proves the finite rhombus cobordism theorem of Robert
Miranda's *Cobordism of Domes Over Curves* (arXiv:2408.02517), combining planar reduction
(`Papers.arxiv_2408_02517.PlanarReduction`), planar $2$-packing and pentagon cobordisms
(`Papers.arxiv_2408_02517.PentagonCobordism`), and orientable dome gluing
(`Papers.arxiv_2408_02517.CobordismGluing`).

## Main declarations

* Inductive pentagon splitting and planar finite-rhombus cobordism:
  `planarPacking_isOrientablyCobordantToRhombi`, `planar_isOrientablyCobordantToRhombi`.
* Full finite rhombus cobordism theorem: `isEmpty_integralCurve_one`,
  `IsOrientablyCobordantToRhombi.add_le`, `integralCurve_isOrientablyCobordantToRhombi`,
  `integralCurve_isOrientablyCobordantToRhombi_of_one_le`,
  `integralCurve_isOrientablyCobordantToRhombi_exact`.

## Source correspondence

Corresponds to `dome-cobordism.tex`:
* Section 1 (`lines 91–94`):
  `isEmpty_integralCurve_one`, `integralCurve_isOrientablyCobordantToRhombi`,
  `integralCurve_isOrientablyCobordantToRhombi_of_one_le`,
  `integralCurve_isOrientablyCobordantToRhombi_exact`.
* Section 2 (`lines 165–188`):
  `planarPacking_isOrientablyCobordantToRhombi`, `planar_isOrientablyCobordantToRhombi`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2408_02517

open scoped InnerProductSpace

/-! ### 1. Inductive Pentagon Splitting and Planar Finite-Rhombus Cobordism -/

section PlanarCobordism

private theorem unionLengths_eq' {m₁ m₂ : ℕ} (L₁ : Fin m₁ → ℕ) (L₂ : Fin m₂ → ℕ)
    (i : Fin (m₁ + m₂)) :
    unionLengths L₁ L₂ i =
      if h : i.1 < m₁ then L₁ ⟨i.1, h⟩ else L₂ ⟨i.1 - m₁, by omega⟩ := rfl

private theorem unionCurves_eq' {m₁ m₂ : ℕ} {L₁ : Fin m₁ → ℕ} {L₂ : Fin m₂ → ℕ}
    (γ₁ : ∀ i : Fin m₁, IntegralCurve (L₁ i)) (γ₂ : ∀ i : Fin m₂, IntegralCurve (L₂ i))
    (i : Fin (m₁ + m₂)) :
    unionCurves γ₁ γ₂ i =
      if h : i.1 < m₁ then
        (show unionLengths L₁ L₂ i = L₁ ⟨i.1, h⟩ from dite_eq_left h).symm ▸ γ₁ ⟨i.1, h⟩
      else
        (show unionLengths L₁ L₂ i = L₂ ⟨i.1 - m₁, by omega⟩ from dite_eq_right h).symm ▸
          γ₂ ⟨i.1 - m₁, by omega⟩ := rfl

private theorem vertex_cast_symm {a b : ℕ} (h1 : b = a) (h2 : a = b) (γ : IntegralCurve a)
    (x : Fin a) : γ.vertex x = (h1.symm ▸ γ).vertex (h2 ▸ x) := by subst h1; rfl

private theorem curve_vertex_cast_eq {m : ℕ} {L : Fin m → ℕ}
    (γ : ∀ i : Fin m, IntegralCurve (L i)) {a b : Fin m} (hab : a = b)
    {n : ℕ} (ha : n = L a) (hb : n = L b) (k : Fin n) :
    (γ a).vertex (ha ▸ k) = (γ b).vertex (hb ▸ k) := by subst hab; rfl

private theorem unionCurves_last_eq {k n : ℕ} (L : Fin k → ℕ)
    (ρ : ∀ i : Fin k, IntegralCurve (L i)) (γ : IntegralCurve n) :
    unionCurves ρ (fun _ : Fin 1 ↦ γ) (Fin.last k) =
      (show unionLengths L (fun _ : Fin 1 ↦ n) (Fin.last k) = n from
        dite_eq_right (Nat.lt_irrefl k)).symm ▸ γ := by
  rw [unionCurves_eq']; simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]

private theorem unionCurves_castSucc_eq {k n : ℕ} (L : Fin k → ℕ)
    (ρ : ∀ i : Fin k, IntegralCurve (L i)) (γ : IntegralCurve n) (m : Fin k) :
    unionCurves ρ (fun _ : Fin 1 ↦ γ) m.castSucc =
      (show unionLengths L (fun _ : Fin 1 ↦ n) m.castSucc = L m from
        dite_eq_left m.isLt).symm ▸ ρ m := by
  rw [unionCurves_eq']; simp only [Fin.val_castSucc, m.isLt, ↓reduceDIte]

private def cycleFirstToLast (k : ℕ) : Fin (k + 1) ≃ Fin (k + 1) where
  toFun := Fin.cases (Fin.last k) Fin.castSucc
  invFun := Fin.lastCases 0 Fin.succ
  left_inv := Fin.cases (by simp) (fun _ ↦ by simp)
  right_inv := Fin.lastCases (by simp) (fun _ ↦ by simp)

private theorem cobordantToRhombi_move_first_to_last {n k : ℕ} {γ : IntegralCurve n}
    {ρ : Fin k → UnitRhombus} (h : IsOrientablyCobordantToRhombi γ k ρ) :
    HasOrientableDome (m := k + 1)
      (L := unionLengths (fun _ : Fin k ↦ 4) (fun _ : Fin 1 ↦ n))
      (unionCurves ρ (fun _ : Fin 1 ↦ γ)) := by
  let L : Fin k → ℕ := fun _ ↦ 4
  have hcyc0 : ∀ hi : 0 < k + 1, cycleFirstToLast k ⟨0, hi⟩ = Fin.last k := fun _ ↦ by
    change Fin.cases (motive := fun _ ↦ Fin (k + 1)) (Fin.last k) Fin.castSucc 0 = Fin.last k
    exact Fin.cases_zero (motive := fun _ ↦ Fin (k + 1))
  have hcycs : ∀ m : ℕ, ∀ hi : m + 1 < k + 1,
      cycleFirstToLast k ⟨m + 1, hi⟩ = (⟨m, Nat.lt_of_succ_lt_succ hi⟩ : Fin k).castSucc :=
    fun m hi ↦ by
      change Fin.cases (motive := fun _ ↦ Fin (k + 1)) (Fin.last k) Fin.castSucc
        (⟨m, Nat.lt_of_succ_lt_succ hi⟩ : Fin k).succ = _
      exact Fin.cases_succ (motive := fun _ ↦ Fin (k + 1)) _
  have hLlast : unionLengths L (fun _ : Fin 1 ↦ n) (Fin.last k) = n :=
    dite_eq_right (Nat.lt_irrefl k)
  have hLcast : ∀ m : Fin k, unionLengths L (fun _ : Fin 1 ↦ n) m.castSucc = 4 :=
    fun m ↦ dite_eq_left m.isLt
  refine HasOrientableDome.of_equiv (cycleFirstToLast k) (fun i ↦ ?_) (fun i ↦ ?_) h
  · rcases i with ⟨_ | m, hi⟩
    · dsimp only
      rw [hcyc0 hi]
      exact hLlast.symm
    · dsimp only
      rw [hcycs m hi]
      exact (hLcast ⟨m, by omega⟩).symm
  · rcases i with ⟨_ | m, hi⟩ <;> intro j
    · dsimp only at j ⊢
      refine Eq.trans ?_ (curve_vertex_cast_eq (unionCurves ρ (fun _ : Fin 1 ↦ γ))
        (hcyc0 hi).symm hLlast.symm _ j)
      change γ.vertex j = (unionCurves ρ (fun _ : Fin 1 ↦ γ) (Fin.last k)).vertex _
      rw [unionCurves_last_eq]
      exact vertex_cast_symm hLlast _ γ j
    · dsimp only at j ⊢
      let mf : Fin k := ⟨m, by omega⟩
      refine Eq.trans ?_ (curve_vertex_cast_eq (unionCurves ρ (fun _ : Fin 1 ↦ γ))
        (hcycs m hi).symm (hLcast mf).symm _ j)
      change (ρ mf).vertex j = (unionCurves ρ (fun _ : Fin 1 ↦ γ) mf.castSucc).vertex _
      rw [unionCurves_castSucc_eq]
      exact vertex_cast_symm (hLcast mf) _ (ρ mf) j

private theorem exists_inPlane_bisector_point (p₀ normal a b : E3)
    (ha : ⟪a - p₀, normal⟫_ℝ = 0) (hb : ⟪b - p₀, normal⟫_ℝ = 0) (hab : dist a b < 2) :
    ∃ z : E3, ⟪z - p₀, normal⟫_ℝ = 0 ∧ dist z a = 1 ∧ dist z b = 1 := by
  let w : E3 := b - a
  let V : Submodule ℝ E3 := Submodule.span ℝ ({normal, w} : Set E3)
  have hV_le : Module.finrank ℝ V ≤ 2 :=
    (finrank_span_le_card ({normal, w} : Set E3)).trans
      (by simpa using Finset.card_insert_le normal {w})
  have hfinE : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := by simp
  have horth_dim : Module.finrank ℝ V + Module.finrank ℝ Vᗮ = 3 := by
    rw [Submodule.finrank_add_finrank_orthogonal]; exact hfinE
  obtain ⟨⟨e₀, he₀⟩, he₀_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (by omega :
    0 < Module.finrank ℝ Vᗮ)
  have he₀_ne' : e₀ ≠ 0 := fun h ↦ he₀_ne (Subtype.ext h)
  let e : E3 := ‖e₀‖⁻¹ • e₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀_ne')]
  have he_orth_norm : ⟪e, normal⟫_ℝ = 0 := by
    have h1 : ⟪normal, e₀⟫_ℝ = 0 := he₀ normal (Submodule.subset_span (by simp))
    rw [inner_smul_left, real_inner_comm, h1, mul_zero]
  have hew : ⟪w, e⟫_ℝ = 0 := by
    have h1 : ⟪w, e₀⟫_ℝ = 0 := he₀ w (Submodule.subset_span (by simp))
    rw [inner_smul_right, h1, mul_zero]
  have hw_lt4 : ‖w‖ ^ 2 < 4 := by
    have hw_norm : ‖w‖ < 2 := by
      rw [dist_comm, dist_eq_norm] at hab; exact hab
    nlinarith only [norm_nonneg w, hw_norm]
  let m : E3 := (1 / 2 : ℝ) • (a + b)
  let h : ℝ := Real.sqrt (1 - (1 / 4 : ℝ) * ‖w‖ ^ 2)
  have hh_sq : h ^ 2 = 1 - (1 / 4 : ℝ) * ‖w‖ ^ 2 := Real.sq_sqrt (by linarith only [hw_lt4])
  let z : E3 := m + h • e
  have hz_plane : ⟪z - p₀, normal⟫_ℝ = 0 := by
    have hsub : z - p₀ = (1 / 2 : ℝ) • ((a - p₀) + (b - p₀)) + h • e := by
      simp only [z, m]; module
    rw [hsub, inner_add_left, inner_smul_left, inner_add_left, inner_smul_left, ha, hb,
      he_orth_norm]
    ring
  have hza : ‖z - a‖ ^ 2 = 1 := by
    have hsub : z - a = (1 / 2 : ℝ) • w + h • e := by simp only [z, m, w]; module
    rw [hsub, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      he_norm, mul_one, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, hew,
      mul_zero, mul_zero, mul_zero, add_zero, hh_sq]
    ring
  have hzb : ‖z - b‖ ^ 2 = 1 := by
    have hsub : z - b = -(1 / 2 : ℝ) • w + h • e := by simp only [z, m, w]; module
    rw [hsub, norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      he_norm, mul_one, mul_pow, sq_abs, sq_abs, inner_smul_left, inner_smul_right, hew,
      mul_zero, mul_zero, mul_zero, add_zero, hh_sq]
    ring
  refine ⟨z, hz_plane, ?_, ?_⟩
  · rw [dist_eq_norm]; exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hza.trans (one_pow 2).symm)
  · rw [dist_eq_norm]; exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (hzb.trans (one_pow 2).symm)

private def splitRev (n : ℕ) (e : Fin ((n + 2) + (n + 2))) : Fin ((n + 2) + (n + 2)) :=
  if h : e.1 < n + 2 then ⟨e.1 + (n + 2), by have := e.isLt; omega⟩
  else ⟨e.1 - (n + 2), by have := e.isLt; omega⟩

private theorem splitRev_val (n : ℕ) (e : Fin ((n + 2) + (n + 2))) :
    (splitRev n e).1 = if e.1 < n + 2 then e.1 + (n + 2) else e.1 - (n + 2) := by
  unfold splitRev; split_ifs <;> rfl

private def splitFwdSrc (n : ℕ) (k : Fin (n + 2)) : Fin (n + 1) :=
  if h : k.1 < n then ⟨k.1, by omega⟩
  else if k.1 = n then ⟨0, by omega⟩ else ⟨n, by omega⟩

private theorem splitFwdSrc_val (n : ℕ) (k : Fin (n + 2)) :
    (splitFwdSrc n k).1 = if k.1 < n then k.1 else if k.1 = n then 0 else n := by
  unfold splitFwdSrc; split_ifs <;> rfl

private def splitFwdDst (n : ℕ) (hn : 6 ≤ n) (k : Fin (n + 2)) : Fin (n + 1) :=
  if h : k.1 < n then ⟨(nextIdx ⟨k.1, h⟩).1, by have := (nextIdx ⟨k.1, h⟩).isLt; omega⟩
  else if k.1 = n then ⟨n, by omega⟩ else ⟨3, by omega⟩

private theorem splitFwdDst_val (n : ℕ) (hn : 6 ≤ n) (k : Fin (n + 2)) :
    (splitFwdDst n hn k).1 = if k.1 < n then (k.1 + 1) % n else if k.1 = n then n else 3 := by
  unfold splitFwdDst; split_ifs <;> simp [nextIdx_val]

private def splitSrc (n : ℕ) (hn : 6 ≤ n) (e : Fin ((n + 2) + (n + 2))) : Fin (n + 1) :=
  if h : e.1 < n + 2 then splitFwdSrc n ⟨e.1, h⟩
  else splitFwdDst n hn ⟨e.1 - (n + 2), by have := e.isLt; omega⟩

private theorem splitSrc_val (n : ℕ) (hn : 6 ≤ n) (e : Fin ((n + 2) + (n + 2))) :
    (splitSrc n hn e).1 =
      if e.1 < n + 2 then (if e.1 < n then e.1 else if e.1 = n then 0 else n)
      else (if e.1 - (n + 2) < n then (e.1 - (n + 2) + 1) % n
            else if e.1 - (n + 2) = n then n else 3) := by
  unfold splitSrc splitFwdSrc splitFwdDst; dsimp only; split_ifs <;> simp [nextIdx_val]

private def splitDst (n : ℕ) (hn : 6 ≤ n) (e : Fin ((n + 2) + (n + 2))) : Fin (n + 1) :=
  if h : e.1 < n + 2 then splitFwdDst n hn ⟨e.1, h⟩
  else splitFwdSrc n ⟨e.1 - (n + 2), by have := e.isLt; omega⟩

private theorem splitDst_val (n : ℕ) (hn : 6 ≤ n) (e : Fin ((n + 2) + (n + 2))) :
    (splitDst n hn e).1 =
      if e.1 < n + 2 then (if e.1 < n then (e.1 + 1) % n else if e.1 = n then n else 3)
      else (if e.1 - (n + 2) < n then e.1 - (n + 2)
            else if e.1 - (n + 2) = n then 0 else n) := by
  unfold splitDst splitFwdSrc splitFwdDst; dsimp only; split_ifs <;> simp [nextIdx_val]

private def splitBackFwd (n : ℕ) (j : Fin (n - 1)) : ℕ :=
  if j.1 < n - 3 then n - 1 - j.1 else if j.1 = n - 3 then n + 1 else n

private theorem splitBackFwd_lt {n : ℕ} (hn : 6 ≤ n) (j : Fin (n - 1)) :
    splitBackFwd n j < n + 2 := by
  have hj := j.isLt; unfold splitBackFwd; split_ifs <;> omega

private def splitBackEdge (n : ℕ) (j : Fin (n - 1)) : Fin ((n + 2) + (n + 2)) :=
  ⟨splitBackFwd n j + (n + 2), by have := j.isLt; unfold splitBackFwd; split_ifs <;> omega⟩

private def splitBdry (n : ℕ) (hn : 6 ≤ n) (c : Fin 3) : List (Fin ((n + 2) + (n + 2))) :=
  match c with
  | ⟨0, _⟩ => List.ofFn (fun j : Fin n ↦ (⟨j.1, by have := j.isLt; omega⟩ :
      Fin ((n + 2) + (n + 2))))
  | ⟨1, _⟩ => [⟨n, by omega⟩, ⟨n + 1, by omega⟩, ⟨2 + (n + 2), by omega⟩,
      ⟨1 + (n + 2), by omega⟩, ⟨0 + (n + 2), by omega⟩]
  | ⟨2, _⟩ => List.ofFn (splitBackEdge n)

private theorem splitSrc_add_val (n : ℕ) (hn : 6 ≤ n) (x : ℕ) (hx : x < n + 2) :
    (splitSrc n hn ⟨x + (n + 2), by omega⟩).1 =
      if x < n then (x + 1) % n else if x = n then n else 3 := by
  simp only [splitSrc_val, show ¬ x + (n + 2) < n + 2 by omega, Nat.add_sub_cancel, ↓reduceIte]

private theorem splitDst_add_val (n : ℕ) (hn : 6 ≤ n) (x : ℕ) (hx : x < n + 2) :
    (splitDst n hn ⟨x + (n + 2), by omega⟩).1 =
      if x < n then x else if x = n then 0 else n := by
  simp only [splitDst_val, show ¬ x + (n + 2) < n + 2 by omega, Nat.add_sub_cancel, ↓reduceIte]

private def splitBackFwdNat (n k : ℕ) : ℕ :=
  if k < n - 3 then n - 1 - k else if k = n - 3 then n + 1 else n

private theorem splitBackFwd_eq_nat (n : ℕ) (j : Fin (n - 1)) :
    splitBackFwd n j = splitBackFwdNat n j.1 := rfl

private theorem splitFront_closed (n : ℕ) (hn : 6 ≤ n) (k : ℕ) (hk : k < n) :
    splitDst n hn ⟨k, by omega⟩ =
      splitSrc n hn ⟨(k + 1) % n, Nat.lt_trans (Nat.mod_lt (k + 1) (by omega)) (by omega)⟩ := by
  have hmod : (k + 1) % n < n := Nat.mod_lt _ (by omega)
  ext
  simp only [splitDst_val, splitSrc_val, show k < n + 2 by omega, hk,
    show (k + 1) % n < n + 2 by omega, hmod, ↓reduceIte]

private theorem splitBackFwdNat_lt {n : ℕ} (hn : 6 ≤ n) {k : ℕ} (_hk : k < n - 1) :
    splitBackFwdNat n k < n + 2 := by
  unfold splitBackFwdNat; split_ifs <;> omega

private theorem splitBack_closed (n : ℕ) (hn : 6 ≤ n) (k : ℕ) (hk : k < n - 1) :
    splitDst n hn (splitBackEdge n ⟨k, hk⟩) =
      splitSrc n hn (splitBackEdge n ⟨(k + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩) := by
  ext
  change (splitDst n hn ⟨splitBackFwdNat n k + (n + 2), by
      have := splitBackFwdNat_lt hn hk; omega⟩).1 =
    (splitSrc n hn ⟨splitBackFwdNat n ((k + 1) % (n - 1)) + (n + 2), by
      have := splitBackFwdNat_lt hn (Nat.mod_lt (k + 1) (by omega : 0 < n - 1)); omega⟩).1
  rw [splitDst_add_val n hn _ (splitBackFwdNat_lt hn hk),
    splitSrc_add_val n hn _ (splitBackFwdNat_lt hn (Nat.mod_lt _ (by omega)))]
  unfold splitBackFwdNat
  by_cases h4 : k < n - 4
  · have hm : (k + 1) % (n - 1) = k + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hm]
    split_ifs <;> try omega
    rw [show n - 1 - (k + 1) + 1 = n - 1 - k by omega]
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · by_cases he4 : k = n - 4
    · have hm : (k + 1) % (n - 1) = n - 3 := by
        rw [show k + 1 = n - 3 by omega]; exact Nat.mod_eq_of_lt (by omega)
      simp only [hm]; split_ifs <;> omega
    · by_cases he3 : k = n - 3
      · have hm : (k + 1) % (n - 1) = n - 2 := by
          rw [show k + 1 = n - 2 by omega]; exact Nat.mod_eq_of_lt (by omega)
        simp only [hm]; split_ifs <;> omega
      · have he2 : k = n - 2 := by omega
        have hm : (k + 1) % (n - 1) = 0 := by
          rw [show k + 1 = n - 1 by omega]; exact Nat.mod_self _
        simp only [hm]; split_ifs <;> try omega
        rw [Nat.sub_zero, show n - 1 + 1 = n by omega, Nat.mod_self]

private def splitPentagonSurface (n : ℕ) (hn : 6 ≤ n) : OrientedGraphSurface 3 where
  numVerts := n + 1; numEdges := (n + 2) + (n + 2); rev := splitRev n
  rev_rev e := by ext; have he := e.isLt; simp only [splitRev_val]; split_ifs <;> omega
  rev_ne e h := by
    have he := e.isLt; have hv := congrArg Fin.val h
    simp only [splitRev_val] at hv; split_ifs at hv <;> omega
  src := splitSrc n hn; dst := splitDst n hn
  src_rev e := by
    ext; have he := e.isLt
    have hsub : e.1 + (n + 2) - (n + 2) = e.1 := Nat.add_sub_cancel _ _
    simp only [splitSrc_val, splitDst_val, splitRev_val]
    by_cases h : e.1 < n + 2
    · simp only [h, ↓reduceIte, show ¬ e.1 + (n + 2) < n + 2 by omega, hsub]
    · simp only [h, ↓reduceIte, show e.1 - (n + 2) < n + 2 by omega]
  numTris := 0; tri t _ := t.elim0; tri_closed t _ := t.elim0
  bdry := splitBdry n hn
  bdry_nonempty c := by
    fin_cases c
    · intro h; have := congrArg List.length h; simp [splitBdry] at this; omega
    · simp [splitBdry]
    · intro h; have := congrArg List.length h; simp [splitBdry] at this; omega
  bdry_closed c j := by
    simp only [Fin.getElem_fin]
    have h0n : 0 < n := by omega
    have h1n : 1 < n := by omega
    have h2n : 2 < n := by omega
    have h3n : 3 < n := by omega
    rcases c with ⟨_ | _ | _ | c, hc⟩
    · have hlen0 : (splitBdry n hn ⟨0, hc⟩).length = n := by
        change (List.ofFn _).length = n; simp
      have hj : j.1 < n := Nat.lt_of_lt_of_eq j.isLt hlen0
      have hn_idx : (nextIdx j).1 = (j.1 + 1) % n :=
        (nextIdx_val j).trans (congrArg ((j.1 + 1) % ·) hlen0)
      have he1 : (splitBdry n hn ⟨0, hc⟩)[j.1]'j.isLt = ⟨j.1, by omega⟩ := by
        have hi : j.1 < (List.ofFn (fun k : Fin n ↦ (⟨k.1, by have := k.isLt; omega⟩ :
            Fin ((n + 2) + (n + 2))))).length := j.isLt
        exact List.getElem_ofFn hi
      have he2 : (splitBdry n hn ⟨0, hc⟩)[(nextIdx j).1]'(nextIdx j).isLt =
          ⟨(j.1 + 1) % n, by have := Nat.mod_lt (j.1 + 1) h0n; omega⟩ := by
        have hi : (nextIdx j).1 < (List.ofFn (fun k : Fin n ↦ (⟨k.1, by have := k.isLt; omega⟩ :
            Fin ((n + 2) + (n + 2))))).length := (nextIdx j).isLt
        exact (List.getElem_ofFn hi).trans (Fin.ext hn_idx)
      rw [he1, he2]
      exact splitFront_closed n hn j.1 hj
    · dsimp only [splitBdry] at j ⊢
      fin_cases j
      · ext; simp [splitDst_val, splitSrc_val, nextIdx_val]
      · ext; simp [splitDst_val, splitSrc_val, nextIdx_val, h2n, Nat.mod_eq_of_lt h3n]
      · ext; simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.length_cons,
          List.length_nil, Nat.reduceAdd, nextIdx_val]
        simp [splitDst_val, splitSrc_val, h1n, h2n, Nat.mod_eq_of_lt h2n]
      · ext; simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.length_cons,
          List.length_nil, Nat.reduceAdd, nextIdx_val]
        simp [splitDst_val, splitSrc_val, h0n, h1n, Nat.mod_eq_of_lt h1n]
      · ext; simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.length_cons,
          List.length_nil, Nat.reduceAdd, nextIdx_val]
        simp [splitDst_val, splitSrc_val, h0n]
    · have hlen2 : (splitBdry n hn ⟨2, hc⟩).length = n - 1 := by
        change (List.ofFn (splitBackEdge n)).length = n - 1; simp
      have hj : j.1 < n - 1 := Nat.lt_of_lt_of_eq j.isLt hlen2
      have hn_idx : (nextIdx j).1 = (j.1 + 1) % (n - 1) :=
        (nextIdx_val j).trans (congrArg ((j.1 + 1) % ·) hlen2)
      have he1 : (splitBdry n hn ⟨2, hc⟩)[j.1]'j.isLt = splitBackEdge n ⟨j.1, hj⟩ := by
        have hi : j.1 < (List.ofFn (splitBackEdge n)).length := j.isLt
        exact List.getElem_ofFn hi
      have he2 : (splitBdry n hn ⟨2, hc⟩)[(nextIdx j).1]'(nextIdx j).isLt =
          splitBackEdge n ⟨(j.1 + 1) % (n - 1), Nat.mod_lt _ (by omega)⟩ := by
        have hi : (nextIdx j).1 < (List.ofFn (splitBackEdge n)).length := (nextIdx j).isLt
        exact (List.getElem_ofFn hi).trans (congrArg (splitBackEdge n) (Fin.ext hn_idx))
      rw [he1, he2]
      exact splitBack_closed n hn j.1 hj
    · omega
  oriented_edge_count e := by
    have he_lt := e.isLt
    change 0 + (((splitBdry n hn 0).map (splitRev n)).count e +
      (((splitBdry n hn 1).map (splitRev n)).count e +
        (((splitBdry n hn 2).map (splitRev n)).count e + 0))) = 1
    dsimp only [splitBdry]
    have hb1_iff : (([⟨n, by omega⟩, ⟨n + 1, by omega⟩, ⟨2 + (n + 2), by omega⟩,
        ⟨1 + (n + 2), by omega⟩, ⟨0 + (n + 2), by omega⟩] :
        List (Fin ((n + 2) + (n + 2)))).map (splitRev n)).count e =
        if e.1 ≤ 2 ∨ e.1 = n + (n + 2) ∨ e.1 = (n + 1) + (n + 2) then 1 else 0 := by
      have hr0 : splitRev n ⟨n, by omega⟩ = ⟨n + (n + 2), by omega⟩ := by
        ext; simp [splitRev_val]
      have hr1 : splitRev n ⟨n + 1, by omega⟩ = ⟨(n + 1) + (n + 2), by omega⟩ := by
        ext; simp [splitRev_val]
      have hr2 : splitRev n ⟨2 + (n + 2), by omega⟩ = ⟨2, by omega⟩ := by
        ext; simp [splitRev_val]
      have hr3 : splitRev n ⟨1 + (n + 2), by omega⟩ = ⟨1, by omega⟩ := by
        ext; simp [splitRev_val]
      have hr4 : splitRev n ⟨0 + (n + 2), by omega⟩ = ⟨0, by omega⟩ := by
        ext; simp [splitRev_val]
      simp only [List.map_cons, List.map_nil, hr0, hr1, hr2, hr3, hr4,
        List.count_cons, List.count_nil, beq_iff_eq, Fin.ext_iff]
      split_ifs <;> omega
    by_cases he : e.1 < n + 2
    · have hb0 : ((List.ofFn (fun j : Fin n ↦ (⟨j.1, by have := j.isLt; omega⟩ :
          Fin ((n + 2) + (n + 2))))).map (splitRev n)).count e = 0 := by
        rw [List.count_eq_zero, List.mem_map]; rintro ⟨x, hx, hEq⟩
        rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
        have hj := j.isLt
        have hv := congrArg Fin.val hEq; simp only [splitRev_val] at hv; split_ifs at hv <;> omega
      have hb2_iff : ((List.ofFn (splitBackEdge n)).map (splitRev n)).count e =
          if e.1 ≤ 2 then 0 else 1 := by
        rw [List.map_ofFn, List.count_ofFn]
        have hrev_back : ∀ j : Fin (n - 1), splitRev n (splitBackEdge n j) =
            ⟨splitBackFwd n j, by have := splitBackFwd_lt hn j; omega⟩ := fun j ↦ by
          have := splitBackFwd_lt hn j
          ext; simp only [splitRev_val, splitBackEdge]; split_ifs <;> omega
        simp_rw [Function.comp_def, hrev_back]
        split_ifs with hle2
        · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _ hEq
          have hv := congrArg Fin.val hEq; dsimp [splitBackFwd] at hv; split_ifs at hv <;> omega
        · let j₀ : Fin (n - 1) :=
            if h1 : e.1 = n then ⟨n - 2, by omega⟩
            else if h2 : e.1 = n + 1 then ⟨n - 3, by omega⟩
            else ⟨n - 1 - e.1, by omega⟩
          have hj₀_val : j₀.1 =
              if e.1 = n then n - 2 else if e.1 = n + 1 then n - 3 else n - 1 - e.1 := by
            dsimp only [j₀]; split_ifs <;> rfl
          rw [Finset.card_eq_one]; refine ⟨j₀, ?_⟩; ext j
          have hj := j.isLt
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Fin.ext_iff, hj₀_val]
          refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
          · dsimp [splitBackFwd] at hEq; split_ifs at hEq ⊢ <;> omega
          · dsimp [splitBackFwd]; split_ifs at hEq ⊢ <;> omega
      rw [hb0, hb1_iff, hb2_iff]; split_ifs <;> omega
    · have hb2 : ((List.ofFn (splitBackEdge n)).map (splitRev n)).count e = 0 := by
        rw [List.count_eq_zero, List.mem_map]; rintro ⟨x, hx, hEq⟩
        rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
        have := splitBackFwd_lt hn j
        have hv := congrArg Fin.val hEq; simp only [splitRev_val, splitBackEdge] at hv
        split_ifs at hv <;> omega
      have hb0_iff : ((List.ofFn (fun j : Fin n ↦ (⟨j.1, by have := j.isLt; omega⟩ :
          Fin ((n + 2) + (n + 2))))).map (splitRev n)).count e =
          if e.1 < n + (n + 2) then 1 else 0 := by
        split_ifs with hlt
        · rw [List.map_ofFn, List.count_ofFn, Finset.card_eq_one]
          refine ⟨⟨e.1 - (n + 2), by omega⟩, ?_⟩; ext j
          have hj := j.isLt
          simp only [Function.comp_def, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton, Fin.ext_iff, splitRev_val]
          split_ifs <;> omega
        · rw [List.count_eq_zero, List.mem_map]; rintro ⟨x, hx, hEq⟩
          rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
          have hj := j.isLt
          have hv := congrArg Fin.val hEq; simp only [splitRev_val] at hv
          split_ifs at hv <;> omega
      rw [hb0_iff, hb1_iff, hb2]; split_ifs <;> omega

private def splitPentCurve {n : ℕ} (hn : 6 ≤ n) (γ : IntegralCurve n) (z : E3)
    (hz0 : dist z (γ.vertex ⟨0, by omega⟩) = 1)
    (hz3 : dist z (γ.vertex ⟨3, by omega⟩) = 1) : IntegralCurve 5 where
  vertex := ![γ.vertex ⟨0, by omega⟩, γ.vertex ⟨1, by omega⟩,
    γ.vertex ⟨2, by omega⟩, γ.vertex ⟨3, by omega⟩, z]
  unit_edge k := by
    fin_cases k
    · have h := γ.unit_edge ⟨0, by omega⟩
      have hn0 : nextIdx (⟨0, by omega⟩ : Fin n) = ⟨1, by omega⟩ := by
        ext; simp [nextIdx_val, Nat.mod_eq_of_lt (by omega : 1 < n)]
      rwa [show nextIdx ⟨0, by decide⟩ = ⟨1, by decide⟩ by decide, ← hn0]
    · have h := γ.unit_edge ⟨1, by omega⟩
      have hn1 : nextIdx (⟨1, by omega⟩ : Fin n) = ⟨2, by omega⟩ := by
        ext; simp [nextIdx_val, Nat.mod_eq_of_lt (by omega : 2 < n)]
      rwa [show nextIdx ⟨1, by decide⟩ = ⟨2, by decide⟩ by decide, ← hn1]
    · have h := γ.unit_edge ⟨2, by omega⟩
      have hn2 : nextIdx (⟨2, by omega⟩ : Fin n) = ⟨3, by omega⟩ := by
        ext; simp [nextIdx_val, Nat.mod_eq_of_lt (by omega : 3 < n)]
      rwa [show nextIdx ⟨2, by decide⟩ = ⟨3, by decide⟩ by decide, ← hn2]
    · rw [show nextIdx ⟨3, by decide⟩ = ⟨4, by decide⟩ by decide, dist_comm]; exact hz3
    · rw [show nextIdx ⟨4, by decide⟩ = ⟨0, by decide⟩ by decide]; exact hz0

private def splitRestCurve {n : ℕ} (hn : 6 ≤ n) (γ : IntegralCurve n) (z : E3)
    (hz0 : dist z (γ.vertex ⟨0, by omega⟩) = 1)
    (hz3 : dist z (γ.vertex ⟨3, by omega⟩) = 1) : IntegralCurve (n - 1) where
  vertex k := if k.1 = 0 then γ.vertex ⟨0, by omega⟩
    else if k.1 = 1 then z else γ.vertex ⟨k.1 + 1, by have := k.isLt; omega⟩
  unit_edge k := by
    have hk := k.isLt
    have := hn
    by_cases hk0 : k.1 = 0
    · have hnext : nextIdx k = ⟨1, by omega⟩ := by
        ext; simp [nextIdx_val, hk0, Nat.mod_eq_of_lt (by omega : 1 < n - 1)]
      rw [hnext]; simp only [hk0, ↓reduceIte, one_ne_zero]; rw [dist_comm]; exact hz0
    · by_cases hk1 : k.1 = 1
      · have hnext : nextIdx k = ⟨2, by omega⟩ := by
          ext; simp [nextIdx_val, hk1, Nat.mod_eq_of_lt (by omega : 2 < n - 1)]
        rw [hnext]; simp only [hk1, ↓reduceIte, show (2 : ℕ) ≠ 0 by omega,
          show (2 : ℕ) ≠ 1 by omega]; exact hz3
      · by_cases hlast : k.1 + 1 = n - 1
        · have hnext : nextIdx k = ⟨0, by omega⟩ := by
            ext; simp [nextIdx_val, hlast]
          rw [hnext]; simp only [hk0, hk1, ↓reduceIte]
          have hidx : nextIdx (⟨k.1 + 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
            ext; simp [nextIdx_val, show k.1 + 1 + 1 = n by omega]
          rw [← hidx]; exact γ.unit_edge ⟨k.1 + 1, by omega⟩
        · have hnext : nextIdx k = ⟨k.1 + 1, by omega⟩ := by
            ext; simp [nextIdx_val, Nat.mod_eq_of_lt (by omega : k.1 + 1 < n - 1)]
          rw [hnext]; simp only [hk0, hk1, ↓reduceIte, show k.1 + 1 ≠ 0 by omega,
            show k.1 + 1 ≠ 1 by omega]
          have hidx : nextIdx (⟨k.1 + 1, by omega⟩ : Fin n) = ⟨k.1 + 1 + 1, by omega⟩ := by
            ext; simp [nextIdx_val, Nat.mod_eq_of_lt (by omega : k.1 + 1 + 1 < n)]
          rw [← hidx]; exact γ.unit_edge ⟨k.1 + 1, by omega⟩

private theorem getElem_cast_eq {α : Type*} (xs ys : List α) (hxy : xs = ys)
    {m : ℕ} (hm : xs.length = m) (j : Fin m) :
    xs[hm.symm ▸ j] = ys[j.1]'(hxy ▸ hm ▸ j.isLt) := by
  subst hxy; subst hm; rfl

private theorem splitPentagon_hasOrientableDome {n : ℕ} (hn : 6 ≤ n) (γ : IntegralCurve n)
    (z : E3) (hz0 : dist z (γ.vertex ⟨0, by omega⟩) = 1)
    (hz3 : dist z (γ.vertex ⟨3, by omega⟩) = 1) :
    ∃ (S : OrientedGraphSurface 3) (v : Fin S.numVerts → E3),
      (∀ e : Fin S.numEdges, dist (v (S.src e)) (v (S.dst e)) = 1) ∧
      (∃ (hlen : (S.bdry 0).length = n) (rev : Bool),
        ∀ j : Fin n, v (S.src ((S.bdry 0)[hlen.symm ▸ j])) =
          (if rev then γ.reverse else γ).vertex j) ∧
      (∃ (hlen : (S.bdry 1).length = 5) (rev : Bool),
        ∀ j : Fin 5, v (S.src ((S.bdry 1)[hlen.symm ▸ j])) =
          (if rev then (splitPentCurve hn γ z hz0 hz3).reverse
           else splitPentCurve hn γ z hz0 hz3).vertex j) ∧
      (∃ (hlen : (S.bdry 2).length = n - 1) (rev : Bool),
        ∀ j : Fin (n - 1), v (S.src ((S.bdry 2)[hlen.symm ▸ j])) =
          (if rev then (splitRestCurve hn γ z hz0 hz3).reverse
           else splitRestCurve hn γ z hz0 hz3).vertex j) := by
  let v : Fin (splitPentagonSurface n hn).numVerts → E3 :=
    fun u ↦ if hu : u.1 < n then γ.vertex ⟨u.1, hu⟩ else z
  refine ⟨splitPentagonSurface n hn, v, fun e ↦ ?_, ?_, ?_, ?_⟩
  · have hstep : ∀ k : Fin (n + 2),
        dist (v (splitFwdSrc n k)) (v (splitFwdDst n hn k)) = 1 :=
      fun k ↦ by
        unfold splitFwdSrc splitFwdDst; by_cases hk : k.1 < n
        · simp only [hk, ↓reduceDIte, v, (nextIdx ⟨k.1, hk⟩).isLt]
          exact γ.unit_edge ⟨k.1, hk⟩
        · by_cases hkn : k.1 = n
          · simp only [hkn, ↓reduceIte, v, show 0 < n by omega, lt_self_iff_false, ↓reduceDIte]
            rw [dist_comm]; exact hz0
          · simp only [hk, hkn, ↓reduceIte, v, lt_self_iff_false, show 3 < n by omega, ↓reduceDIte]
            exact hz3
    change dist (v (splitSrc n hn e)) (v (splitDst n hn e)) = 1
    unfold splitSrc splitDst; split_ifs with he
    · exact hstep ⟨e.1, he⟩
    · rw [dist_comm]; exact hstep ⟨e.1 - (n + 2), by have := e.isLt; omega⟩
  · have hlen0 : ((splitPentagonSurface n hn).bdry 0).length = n := by
      simp [splitPentagonSurface, splitBdry]
    refine ⟨hlen0, false, fun j ↦ ?_⟩
    have hj := j.isLt
    have h0 : ((splitPentagonSurface n hn).bdry 0)[hlen0.symm ▸ j] =
        (⟨j.1, by dsimp [splitPentagonSurface]; omega⟩ :
          Fin (splitPentagonSurface n hn).numEdges) := by
      exact (getElem_cast_eq _ _ rfl hlen0 j).trans (List.getElem_ofFn _)
    rw [h0]
    change v (splitSrc n hn ⟨j.1, by omega⟩) = γ.vertex j
    unfold splitSrc splitFwdSrc; simp [show j.1 < n + 2 by omega, hj, v]
  · refine ⟨rfl, true, fun j ↦ ?_⟩
    fin_cases j
    · change v (splitSrc n hn ⟨n, by omega⟩) = γ.vertex ⟨0, by omega⟩
      simp [splitSrc, splitFwdSrc, v, show 0 < n by omega]
    · change v (splitSrc n hn ⟨n + 1, by omega⟩) = z
      simp [splitSrc, splitFwdSrc, v]
    · change v (splitSrc n hn ⟨2 + (n + 2), by omega⟩) = γ.vertex ⟨3, by omega⟩
      simp [splitSrc, splitFwdDst, v, nextIdx_val, show 2 < n by omega,
        Nat.mod_eq_of_lt (show 3 < n by omega), show 3 < n by omega]
    · change v (splitSrc n hn ⟨1 + (n + 2), by omega⟩) = γ.vertex ⟨2, by omega⟩
      simp [splitSrc, splitFwdDst, v, nextIdx_val, show 1 < n by omega,
        Nat.mod_eq_of_lt (show 2 < n by omega), show 2 < n by omega]
    · change v (splitSrc n hn ⟨0 + (n + 2), by omega⟩) = γ.vertex ⟨1, by omega⟩
      simp [splitSrc, splitFwdDst, v, nextIdx_val, show 0 < n by omega,
        Nat.mod_eq_of_lt (show 1 < n by omega), show 1 < n by omega]
  · have hlen2 : ((splitPentagonSurface n hn).bdry 2).length = n - 1 := by
      simp [splitPentagonSurface, splitBdry]
    refine ⟨hlen2, true, fun j ↦ ?_⟩
    have hj := j.isLt
    have h2 : ((splitPentagonSurface n hn).bdry 2)[hlen2.symm ▸ j] = splitBackEdge n ⟨j.1, hj⟩ := by
      exact (getElem_cast_eq _ (List.ofFn (splitBackEdge n)) rfl hlen2 j).trans
        (List.getElem_ofFn _)
    refine (congrArg (fun e ↦ v ((splitPentagonSurface n hn).src e)) h2).trans ?_
    change v (splitSrc n hn (splitBackEdge n ⟨j.1, hj⟩)) =
      (splitRestCurve hn γ z hz0 hz3).reverse.vertex j
    have hsrc : splitSrc n hn (splitBackEdge n ⟨j.1, hj⟩) =
        splitFwdDst n hn ⟨splitBackFwd n ⟨j.1, hj⟩, splitBackFwd_lt hn ⟨j.1, hj⟩⟩ := by
      ext; simp [splitSrc_val, splitFwdDst_val, splitBackEdge]
    rw [hsrc]
    unfold splitFwdDst splitBackFwd
    have := hn
    simp only [IntegralCurve.reverse_vertex, splitRestCurve, revIdx_val, nextIdx_val]
    dsimp only [v]
    by_cases hj0 : j.1 = 0
    · simp only [hj0, ↓reduceIte, Nat.sub_zero, show 0 < n - 3 by omega,
        show n - 1 < n by omega, show n - 1 + 1 = n by omega, Nat.mod_self,
        show 0 < n by omega, ↓reduceDIte]
    · have hmod1 : (n - 1 - j.1) % (n - 1) = n - 1 - j.1 := Nat.mod_eq_of_lt (by omega)
      simp only [hmod1]
      by_cases hj_mid : j.1 < n - 3
      · have hmod2 : (n - 1 - j.1 + 1) % n = n - j.1 := by
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simp only [hj_mid, ↓reduceIte, hmod2,
          show n - 1 - j.1 < n by omega, show n - j.1 < n by omega, ↓reduceDIte,
          show n - 1 - j.1 ≠ 0 by omega, show n - 1 - j.1 ≠ 1 by omega]
        congr 1; ext; dsimp; omega
      · by_cases hj_pen : j.1 = n - 3
        · simp only [hj_pen, ↓reduceIte, show ¬ n - 3 < n - 3 by omega,
            show ¬ n + 1 < n by omega, show ¬ n + 1 = n by omega, show 3 < n by omega, ↓reduceDIte,
            show n - 1 - (n - 3) ≠ 0 by omega, show n - 1 - (n - 3) ≠ 1 by omega]
          congr 1; ext; dsimp; omega
        · have hj_last : j.1 = n - 2 := by omega
          simp only [hj_last, ↓reduceIte, show ¬ n - 2 < n - 3 by omega,
            show ¬ n - 2 = n - 3 by omega, show ¬ n < n by omega, ↓reduceDIte,
            show n - 1 - (n - 2) = 1 by omega, one_ne_zero]

private def glueSplitOutEquiv (k₁ k₂ : ℕ) : Fin (k₁ + (k₂ + 1)) ≃ Fin ((k₁ + k₂) + 1) where
  toFun := Fin.addCases (fun i₁ ↦ (Fin.castAdd k₂ i₁).succ)
    (Fin.lastCases 0 (fun i₂ ↦ (Fin.natAdd k₁ i₂).succ))
  invFun := Fin.cases (Fin.natAdd k₁ (Fin.last k₂))
    (Fin.addCases (fun i₁ ↦ Fin.castAdd (k₂ + 1) i₁) (fun i₂ ↦ Fin.natAdd k₁ i₂.castSucc))
  left_inv := Fin.addCases (fun _ ↦ by simp)
    (Fin.lastCases
      (by simp only [Fin.addCases_right, Fin.lastCases_last, Fin.cases_zero])
      (fun _ ↦ by simp))
  right_inv := Fin.cases
    (by simp only [Fin.cases_zero, Fin.addCases_right, Fin.lastCases_last])
    (Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp))

private theorem glueSplitOutEquiv_left (k₁ k₂ : ℕ) (i₁ : Fin k₁) :
    glueSplitOutEquiv k₁ k₂ (Fin.castAdd (k₂ + 1) i₁) = (Fin.castAdd k₂ i₁).succ := by
  simp [glueSplitOutEquiv]

private theorem glueSplitOutEquiv_mid (k₁ k₂ : ℕ) :
    glueSplitOutEquiv k₁ k₂ (Fin.natAdd k₁ (Fin.last k₂)) = 0 := by
  simp only [glueSplitOutEquiv, Equiv.coe_fn_mk, Fin.addCases_right, Fin.lastCases_last]

private theorem glueSplitOutEquiv_right (k₁ k₂ : ℕ) (i₂ : Fin k₂) :
    glueSplitOutEquiv k₁ k₂ (Fin.natAdd k₁ i₂.castSucc) = (Fin.natAdd k₁ i₂).succ := by
  simp [glueSplitOutEquiv]

private theorem curve_vertex_of_eq' {m : ℕ} {L : Fin m → ℕ}
    (γ : ∀ i : Fin m, IntegralCurve (L i)) {a b : Fin m} (hab : a = b) (k : Fin (L a)) :
    (γ a).vertex k = (γ b).vertex (congrArg L hab ▸ k) := by subst hab; rfl

private theorem cast_curve_vertex {a b : ℕ} (h : a = b) (γ : IntegralCurve b) (j : Fin a) :
    (h.symm ▸ γ).vertex j = γ.vertex (h ▸ j) := by subst h; rfl

private theorem curve_vertex_of_eq_rhs {m : ℕ} {L : Fin m → ℕ}
    (C : ∀ i : Fin m, IntegralCurve (L i)) {a b : Fin m} (hab : a = b)
    {n : ℕ} (hb : n = L b) (ha : n = L a) (j : Fin n)
    {η : IntegralCurve n} (hη : ∀ k : Fin n, η.vertex k = (C b).vertex (hb ▸ k)) :
    η.vertex j = (C a).vertex (ha ▸ j) := by
  subst hab; exact hη j

private theorem unionCurves_vertex_left' {m₁ m₂ : ℕ} {L₁ : Fin m₁ → ℕ} {L₂ : Fin m₂ → ℕ}
    (γ₁ : ∀ i : Fin m₁, IntegralCurve (L₁ i)) (γ₂ : ∀ i : Fin m₂, IntegralCurve (L₂ i))
    {i : Fin (m₁ + m₂)} (hi : i.1 < m₁) {idx : Fin m₁} (hidx : idx.1 = i.1)
    (hL : unionLengths L₁ L₂ i = L₁ idx) (j : Fin (unionLengths L₁ L₂ i)) :
    (unionCurves γ₁ γ₂ i).vertex j = (γ₁ idx).vertex (hL ▸ j) := by
  have hcast : ∀ {a b : Fin m₁} (hab : a = b) (ha : unionLengths L₁ L₂ i = L₁ a)
      (hb : unionLengths L₁ L₂ i = L₁ b),
      (γ₁ a).vertex (ha ▸ j) = (γ₁ b).vertex (hb ▸ j) := by
    intro a b hab ha hb; subst hab; rfl
  refine Eq.trans ?_ (hcast (Fin.ext hidx.symm) (dite_eq_left hi) hL)
  rw [unionCurves_eq']; simp only [hi, ↓reduceDIte]
  exact cast_curve_vertex (dite_eq_left hi) (γ₁ ⟨i.1, hi⟩) j

private theorem unionCurves_vertex_right' {m₁ m₂ : ℕ} {L₁ : Fin m₁ → ℕ} {L₂ : Fin m₂ → ℕ}
    (γ₁ : ∀ i : Fin m₁, IntegralCurve (L₁ i)) (γ₂ : ∀ i : Fin m₂, IntegralCurve (L₂ i))
    {i : Fin (m₁ + m₂)} (hi : ¬ i.1 < m₁) {idx : Fin m₂} (hidx : idx.1 = i.1 - m₁)
    (hL : unionLengths L₁ L₂ i = L₂ idx) (j : Fin (unionLengths L₁ L₂ i)) :
    (unionCurves γ₁ γ₂ i).vertex j = (γ₂ idx).vertex (hL ▸ j) := by
  have hcast : ∀ {a b : Fin m₂} (hab : a = b) (ha : unionLengths L₁ L₂ i = L₂ a)
      (hb : unionLengths L₁ L₂ i = L₂ b),
      (γ₂ a).vertex (ha ▸ j) = (γ₂ b).vertex (hb ▸ j) := by
    intro a b hab ha hb; subst hab; rfl
  refine Eq.trans ?_ (hcast (Fin.ext hidx.symm) (dite_eq_right hi) hL)
  rw [unionCurves_eq']; simp only [hi, ↓reduceDIte]
  exact cast_curve_vertex (dite_eq_right hi) (γ₂ ⟨i.1 - m₁, by omega⟩) j

private theorem glue_splitPentagon {n k₁ k₂ : ℕ} (hn : 6 ≤ n) (γ : IntegralCurve n)
    (z : E3) (hz0 : dist z (γ.vertex ⟨0, by omega⟩) = 1)
    (hz3 : dist z (γ.vertex ⟨3, by omega⟩) = 1)
    {ρ₁ : Fin k₁ → UnitRhombus} {ρ₂ : Fin k₂ → UnitRhombus}
    (h₁ : IsOrientablyCobordantToRhombi (splitPentCurve hn γ z hz0 hz3) k₁ ρ₁)
    (h₂ : IsOrientablyCobordantToRhombi (splitRestCurve hn γ z hz0 hz3) k₂ ρ₂) :
    IsOrientablyCobordantToRhombi γ (k₁ + k₂) (Fin.append ρ₁ ρ₂) := by
  obtain ⟨S₀, v₀, hunit₀, hb₀₀, hb₀₁, hb₀₂⟩ :=
    splitPentagon_hasOrientableDome hn γ z hz0 hz3
  let L₂ : Fin k₂ → ℕ := fun _ ↦ 4
  let L₁ : Fin k₁ → ℕ := fun _ ↦ 4
  let L_pair : Fin 2 → ℕ := ![n, 5]
  let γ_pair : ∀ i : Fin 2, IntegralCurve (L_pair i) :=
    Fin.cases γ (Fin.cases (splitPentCurve hn γ z hz0 hz3) fun i ↦ i.elim0)
  let S₀_rest : OrientedGraphSurface (2 + 1) :=
    { S₀ with
      bdry := ![S₀.bdry 2, S₀.bdry 0, S₀.bdry 1]
      bdry_nonempty := fun c ↦ by fin_cases c <;> exact S₀.bdry_nonempty _
      bdry_closed := fun c j ↦ by fin_cases c <;> exact S₀.bdry_closed _ j
      oriented_edge_count := fun e ↦ by
        have htot := S₀.oriented_edge_count e
        change (∑ t, ∑ k_1, if S₀.tri t k_1 = e then 1 else 0) +
          (((S₀.bdry 0).map S₀.rev).count e +
            (((S₀.bdry 1).map S₀.rev).count e + (((S₀.bdry 2).map S₀.rev).count e + 0))) = 1
          at htot
        change (∑ t, ∑ k_1, if S₀.tri t k_1 = e then 1 else 0) +
          (((S₀.bdry 2).map S₀.rev).count e +
            (((S₀.bdry 0).map S₀.rev).count e + (((S₀.bdry 1).map S₀.rev).count e + 0))) = 1
        omega }
  have h₁₂ : HasOrientableDome (unionCurves ρ₂ γ_pair) :=
    HasOrientableDome.glueRightFamily (L₂ := L_pair) (γ₂ := γ_pair) (by omega : 1 ≤ n - 1)
      (cobordantToRhombi_move_first_to_last h₂)
      ⟨S₀_rest, v₀, hunit₀, fun i ↦ by
        rcases i with ⟨_ | _ | _ | i, hi⟩ <;> dsimp only
        · exact hb₀₂
        · exact hb₀₀
        · exact hb₀₁
        · omega⟩
  let L_sub : Fin (k₂ + 1) → ℕ := unionLengths L₂ L_pair ∘ Fin.castSucc
  let C_sub : ∀ i : Fin (k₂ + 1), IntegralCurve (L_sub i) :=
    fun i ↦ unionCurves ρ₂ γ_pair i.castSucc
  have heL : (cycleFirstToLast (k₂ + 1)).symm (Fin.last (k₂ + 1)) = ⟨0, Nat.zero_lt_succ _⟩ :=
    Fin.ext (by simp [cycleFirstToLast])
  have heS : ∀ m : Fin (k₂ + 1),
      (cycleFirstToLast (k₂ + 1)).symm m.castSucc = ⟨m.1 + 1, by omega⟩ :=
    fun m ↦ Fin.ext (by simp [cycleFirstToLast])
  let L_mid : Fin ((k₂ + 1) + 1) → ℕ :=
    fun i ↦ match i with | ⟨0, _⟩ => 5 | ⟨j + 1, _⟩ => L_sub ⟨j, by omega⟩
  let C_mid : ∀ i : Fin ((k₂ + 1) + 1), IntegralCurve (L_mid i) := fun i ↦ match i with
    | ⟨0, _⟩ => splitPentCurve hn γ z hz0 hz3 | ⟨j + 1, _⟩ => C_sub ⟨j, by omega⟩
  have eqRec_fin_val : ∀ {a b : ℕ} (h : a = b) (x : Fin a), (h ▸ x).1 = x.1 := fun h x ↦ by
    subst h; rfl
  have h₁₂_pent : HasOrientableDome (m := (k₂ + 1) + 1) (L := L_mid) C_mid := by
    refine HasOrientableDome.of_equiv (cycleFirstToLast (k₂ + 1)).symm (fun i ↦ ?_) (fun i ↦ ?_)
      h₁₂
    · refine Fin.lastCases ?_ (fun m ↦ ?_) i
      · have hidx : (⟨(Fin.last (k₂ + 1)).1 - k₂, by omega⟩ : Fin 2) = 1 :=
          Fin.ext (by simp only [Fin.val_last, Fin.val_one]; omega)
        have hL : unionLengths L₂ L_pair (Fin.last (k₂ + 1)) = 5 :=
          (dite_eq_right (by simp : ¬ (Fin.last (k₂ + 1)).1 < k₂)).trans (congrArg L_pair hidx)
        rw [heL]; exact hL
      · rw [heS m]; exact congrArg (unionLengths L₂ L_pair) (Fin.ext rfl)
    · refine Fin.lastCases ?_ (fun m ↦ ?_) i <;> intro j
      · have hidx : (⟨(Fin.last (k₂ + 1)).1 - k₂, by omega⟩ : Fin 2) = 1 :=
          Fin.ext (by simp only [Fin.val_last, Fin.val_one]; omega)
        have hL : unionLengths L₂ L_pair (Fin.last (k₂ + 1)) = L_pair 1 :=
          (dite_eq_right (by simp : ¬ (Fin.last (k₂ + 1)).1 < k₂)).trans (congrArg L_pair hidx)
        rw [unionCurves_vertex_right' ρ₂ γ_pair (by simp) (by simp) hL j]
        rw [curve_vertex_of_eq' C_mid heL]
        exact congrArg (splitPentCurve hn γ z hz0 hz3).vertex
          (Fin.ext (by simp only [eqRec_fin_val]))
      · rw [curve_vertex_of_eq' C_mid (heS m)]
        exact congrArg (unionCurves ρ₂ γ_pair m.castSucc).vertex
          (Fin.ext (by simp only [eqRec_fin_val]))
  have hglued : HasOrientableDome (unionCurves ρ₁ C_sub) :=
    HasOrientableDome.glueRightFamily (L₂ := L_sub) (γ₂ := C_sub) (by omega : 1 ≤ 5)
      (cobordantToRhombi_move_first_to_last h₁)
      (HasOrientableDome.of_equiv (Equiv.refl _)
        (fun i ↦ by rcases i with ⟨_ | m, hm⟩ <;> rfl)
        (fun i ↦ by
          rcases i with ⟨_ | m, hm⟩ <;> intro j
          · rfl
          · exact congrArg (C_sub ⟨m, by omega⟩).vertex (Fin.ext rfl))
        h₁₂_pent)
  let L_out : Fin ((k₁ + k₂) + 1) → ℕ :=
    fun i ↦ match i with | ⟨0, _⟩ => n | ⟨_ + 1, _⟩ => 4
  let C_out : ∀ i : Fin ((k₁ + k₂) + 1), IntegralCurve (L_out i) := fun i ↦ match i with
    | ⟨0, _⟩ => γ | ⟨j + 1, h⟩ => (Fin.append ρ₁ ρ₂) ⟨j, Nat.lt_of_succ_lt_succ h⟩
  have hres : HasOrientableDome (m := (k₁ + k₂) + 1) (L := L_out) C_out := by
    refine HasOrientableDome.of_equiv (glueSplitOutEquiv k₁ k₂) (fun i ↦ ?_) (fun i ↦ ?_) hglued
    · refine Fin.addCases (fun i₁ ↦ ?_) (Fin.lastCases ?_ (fun i₂ ↦ ?_)) i
      · rw [glueSplitOutEquiv_left]
        exact dite_eq_left (i₁.isLt : (Fin.castAdd (k₂ + 1) i₁).1 < k₁)
      · have hni : ¬ (Fin.natAdd k₁ (Fin.last k₂)).1 < k₁ := by simp
        have hni2 : ¬ (Fin.last k₂).castSucc.1 < k₂ := by simp
        have h1 : unionLengths L₁ L_sub (Fin.natAdd k₁ (Fin.last k₂)) = L_pair 0 := by
          refine (dite_eq_right hni).trans ?_
          have he0 : (⟨(Fin.natAdd k₁ (Fin.last k₂)).1 - k₁, by omega⟩ : Fin (k₂ + 1)) =
              Fin.last k₂ := Fin.ext (by simp)
          rw [he0]; dsimp only [L_sub, Function.comp_def]
          exact (dite_eq_right hni2).trans (congrArg L_pair (Fin.ext (by simp)))
        rw [glueSplitOutEquiv_mid]; exact h1
      · have hni : ¬ (Fin.natAdd k₁ i₂.castSucc).1 < k₁ := by simp
        have hi2 : i₂.castSucc.castSucc.1 < k₂ := i₂.isLt
        have h1 : unionLengths L₁ L_sub (Fin.natAdd k₁ i₂.castSucc) = 4 := by
          refine (dite_eq_right hni).trans ?_
          have he1 : (⟨(Fin.natAdd k₁ i₂.castSucc).1 - k₁, by omega⟩ : Fin (k₂ + 1)) =
              i₂.castSucc := Fin.ext (by simp)
          rw [he1]; dsimp only [L_sub, Function.comp_def]
          exact dite_eq_left hi2
        rw [glueSplitOutEquiv_right]; exact h1
    · refine Fin.addCases (fun i₁ ↦ ?_) (Fin.lastCases ?_ (fun i₂ ↦ ?_)) i <;> intro j
      · have hi : (Fin.castAdd (k₂ + 1) i₁).1 < k₁ := i₁.isLt
        have hL : unionLengths L₁ L_sub (Fin.castAdd (k₂ + 1) i₁) = L₁ i₁ := dite_eq_left hi
        rw [unionCurves_vertex_left' ρ₁ C_sub hi rfl hL j]
        rw [curve_vertex_of_eq' C_out (glueSplitOutEquiv_left k₁ k₂ i₁)]
        change (ρ₁ i₁).vertex _ = (Fin.append ρ₁ ρ₂ ⟨i₁.1, by omega⟩).vertex _
        have hidx : (⟨i₁.1, by omega⟩ : Fin (k₁ + k₂)) = Fin.castAdd k₂ i₁ := rfl
        rw [hidx, Fin.append_left]
        exact congrArg (ρ₁ i₁).vertex (Fin.ext (by simp only [eqRec_fin_val]))
      · have hni : ¬ (Fin.natAdd k₁ (Fin.last k₂)).1 < k₁ := by simp
        have hL1 : unionLengths L₁ L_sub (Fin.natAdd k₁ (Fin.last k₂)) =
            unionLengths L₂ L_pair (Fin.last k₂).castSucc :=
          (dite_eq_right hni).trans (congrArg L_sub (Fin.ext (by simp)))
        have hni2 : ¬ (Fin.last k₂).castSucc.1 < k₂ := by simp
        have hL2 : unionLengths L₂ L_pair (Fin.last k₂).castSucc = L_pair 0 :=
          (dite_eq_right hni2).trans (congrArg L_pair (Fin.ext (by simp)))
        rw [unionCurves_vertex_right' ρ₁ C_sub hni (by simp) hL1 j,
          unionCurves_vertex_right' ρ₂ γ_pair hni2 (by simp) hL2]
        rw [curve_vertex_of_eq' C_out (glueSplitOutEquiv_mid k₁ k₂)]
        exact congrArg γ.vertex (Fin.ext (by simp only [eqRec_fin_val]))
      · have hni : ¬ (Fin.natAdd k₁ i₂.castSucc).1 < k₁ := by simp
        have hL1 : unionLengths L₁ L_sub (Fin.natAdd k₁ i₂.castSucc) =
            unionLengths L₂ L_pair i₂.castSucc.castSucc :=
          (dite_eq_right hni).trans (congrArg L_sub (Fin.ext (by simp)))
        have hi2 : i₂.castSucc.castSucc.1 < k₂ := i₂.isLt
        have hL2 : unionLengths L₂ L_pair i₂.castSucc.castSucc = L₂ i₂ := dite_eq_left hi2
        rw [unionCurves_vertex_right' ρ₁ C_sub hni (by simp) hL1 j,
          unionCurves_vertex_left' ρ₂ γ_pair hi2 rfl hL2]
        rw [curve_vertex_of_eq' C_out (glueSplitOutEquiv_right k₁ k₂ i₂)]
        change (ρ₂ i₂).vertex _ = (Fin.append ρ₁ ρ₂ ⟨k₁ + i₂.1, by omega⟩).vertex _
        have hidx : (⟨k₁ + i₂.1, by omega⟩ : Fin (k₁ + k₂)) = Fin.natAdd k₁ i₂ := rfl
        rw [hidx, Fin.append_right]
        exact congrArg (ρ₂ i₂).vertex (Fin.ext (by simp only [eqRec_fin_val]))
  exact HasOrientableDome.of_equiv (Equiv.refl _)
    (fun i ↦ by rcases i with ⟨_ | m, hm⟩ <;> rfl)
    (fun i ↦ by
      rcases i with ⟨_ | m, hm⟩ <;> intro j
      · rfl
      · exact congrArg ((Fin.append ρ₁ ρ₂ ⟨m, by omega⟩).vertex) (Fin.ext rfl))
    hres

/-- Every planar integral curve of length `n ≥ 5` that is `2`-packing around vertex `0` is
orientably cobordant to at most `3 * (n - 4)` unit rhombi. -/
theorem planarPacking_isOrientablyCobordantToRhombi {n : ℕ} (hn : 5 ≤ n) (γ : IntegralCurve n)
    (hplan : γ.IsPlanar) (hpack : γ.IsPackingAround 2 ⟨0, by omega⟩) :
    ∃ (k : ℕ) (ρ : Fin k → UnitRhombus), k ≤ 3 * (n - 4) ∧ IsOrientablyCobordantToRhombi γ k ρ := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn5 : n = 5
    · subst hn5
      obtain ⟨k, ρ, hk, hcob⟩ := pentagon_isOrientablyCobordantToRhombi γ hplan
      exact ⟨k, ρ, by omega, hcob⟩
    · have hn6 : 6 ≤ n := by omega
      obtain ⟨p₀, normal, hnorm, horth⟩ := (IntegralCurve.isPlanar_iff_exists_normal γ).mp hplan
      have hdist03 : dist (γ.vertex ⟨0, by omega⟩) (γ.vertex ⟨3, by omega⟩) < 2 :=
        hpack ⟨3, by omega⟩
      obtain ⟨z, hz_plane, hz0, hz3⟩ := exists_inPlane_bisector_point p₀ normal
        (γ.vertex ⟨0, by omega⟩) (γ.vertex ⟨3, by omega⟩)
        (horth ⟨0, by omega⟩) (horth ⟨3, by omega⟩) hdist03
      let γ_pent := splitPentCurve hn6 γ z hz0 hz3
      let γ_rest := splitRestCurve hn6 γ z hz0 hz3
      have hpent_plan : γ_pent.IsPlanar := by
        rw [IntegralCurve.isPlanar_iff_exists_normal]
        refine ⟨p₀, normal, hnorm, fun k ↦ ?_⟩
        fin_cases k <;> simp [γ_pent, splitPentCurve, horth, hz_plane]
      have hrest_plan : γ_rest.IsPlanar := by
        rw [IntegralCurve.isPlanar_iff_exists_normal]
        refine ⟨p₀, normal, hnorm, fun k ↦ ?_⟩
        dsimp [γ_rest, splitRestCurve]; split_ifs
        · exact horth _
        · exact hz_plane
        · exact horth _
      have hrest_pack : γ_rest.IsPackingAround 2 ⟨0, by omega⟩ := by
        intro j
        dsimp [γ_rest, splitRestCurve]
        split_ifs with hj0 hj1
        · rw [dist_self]; norm_num
        · rw [dist_comm, hz0]; norm_num
        · exact hpack ⟨j.1 + 1, by have := j.isLt; omega⟩
      obtain ⟨k₁, ρ₁, hk₁, hcob₁⟩ := pentagon_isOrientablyCobordantToRhombi γ_pent hpent_plan
      obtain ⟨k₂, ρ₂, hk₂, hcob₂⟩ := ih (n - 1) (by omega) (by omega) γ_rest hrest_plan hrest_pack
      refine ⟨k₁ + k₂, Fin.append ρ₁ ρ₂, by omega, glue_splitPentagon hn6 γ z hz0 hz3 hcob₁ hcob₂⟩

/-- Every planar integral curve of length `n ≥ 2` is orientably cobordant to at most
`Nat.choose n 2 + 3 * (n - 4)` unit rhombi. -/
theorem planar_isOrientablyCobordantToRhombi {n : ℕ} (hn : 2 ≤ n) (γ : IntegralCurve n)
    (hplan : γ.IsPlanar) :
    ∃ (k : ℕ) (ρ : Fin k → UnitRhombus),
      k ≤ Nat.choose n 2 + 3 * (n - 4) ∧ IsOrientablyCobordantToRhombi γ k ρ := by
  by_cases hn2 : n = 2
  · subst hn2
    exact ⟨0, Fin.elim0, Nat.zero_le _, integralCurve_two_isOrientablyCobordantToRhombi γ⟩
  · by_cases hn3 : n = 3
    · subst hn3
      exact ⟨0, Fin.elim0, Nat.zero_le _, integralCurve_three_isOrientablyCobordantToRhombi γ⟩
    · by_cases hn4 : n = 4
      · subst hn4
        exact ⟨1, fun _ ↦ γ, by decide, unitRhombus_isOrientablyCobordantToRhombi γ⟩
      · have hn5 : 5 ≤ n := by omega
        obtain ⟨γ', k₁, hγ'_plan, hγ'_pack, hk₁, hequiv⟩ :=
          exists_isPacking_two_of_isPlanar hn γ hplan
        obtain ⟨k₂, ρ₂, hk₂, hcob₂⟩ :=
          planarPacking_isOrientablyCobordantToRhombi hn5 γ' hγ'_plan hγ'_pack
        obtain ⟨ρ, hcob⟩ :=
          IsOrientablyRhombusEquiv.trans_cobordantToRhombi (by omega : 1 ≤ n) hequiv hcob₂
        exact ⟨k₁ + k₂, ρ, by omega, hcob⟩

end PlanarCobordism

/-! ### 2. Full Finite Rhombus Cobordism Theorem -/

section FiniteCobordismTheorem

/-- There is no closed integral curve of length `1`, since its sole edge would join `v₀` to
itself at distance `1`. -/
theorem isEmpty_integralCurve_one : IsEmpty (IntegralCurve 1) where
  false γ := by
    have h := γ.unit_edge 0
    have h0 : nextIdx (0 : Fin 1) = 0 := rfl
    rw [h0, dist_self] at h
    exact zero_ne_one h

/-- Monotonicity of `IsOrientablyCobordantToRhombi` in the number of unit rhombi. -/
theorem IsOrientablyCobordantToRhombi.add_le {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {γ : IntegralCurve n}
    {ρ : Fin k₁ → UnitRhombus} (h : IsOrientablyCobordantToRhombi γ k₁ ρ) :
    ∃ ρ' : Fin k₂ → UnitRhombus, IsOrientablyCobordantToRhombi γ k₂ ρ' := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d with
  | zero => exact ⟨ρ, by simpa using h⟩
  | succ d ih =>
    obtain ⟨ρd, hd⟩ := ih (by omega)
    obtain ⟨ρ', h'⟩ := IsOrientablyCobordantToRhombi.add_one hd
    exact ⟨ρ', h'⟩

/-- Every integral curve `γ` of length `n ≥ 2` is orientably cobordant to a finite family of
`k ≤ n ^ 2 + 2 * n - 12` unit rhombi. -/
theorem integralCurve_isOrientablyCobordantToRhombi {n : ℕ} (hn : 2 ≤ n) (γ : IntegralCurve n) :
    ∃ (k : ℕ) (ρ : Fin k → UnitRhombus),
      k ≤ n ^ 2 + 2 * n - 12 ∧ IsOrientablyCobordantToRhombi γ k ρ := by
  by_cases hn2 : n = 2
  · subst hn2; exact ⟨0, Fin.elim0, by omega, integralCurve_two_isOrientablyCobordantToRhombi γ⟩
  · by_cases hn3 : n = 3
    · subst hn3
      exact ⟨0, Fin.elim0, by omega, integralCurve_three_isOrientablyCobordantToRhombi γ⟩
    · by_cases hn4 : n = 4
      · subst hn4
        exact ⟨1, fun _ ↦ γ, by omega, unitRhombus_isOrientablyCobordantToRhombi γ⟩
      · have hn5 : 5 ≤ n := by omega
        obtain ⟨η, hη_plan, ⟨k₁, hk₁, hequiv⟩, _⟩ :=
          exists_planar_isOrientablyRhombusEquiv (by omega : 2 ≤ n) γ
        obtain ⟨k₂, ρ₂, hk₂, hcob₂⟩ :=
          planar_isOrientablyCobordantToRhombi hn η hη_plan
        obtain ⟨ρ, hcob⟩ :=
          IsOrientablyRhombusEquiv.trans_cobordantToRhombi (by omega : 1 ≤ n) hequiv hcob₂
        have hch : 2 * Nat.choose n 2 = n * (n - 1) := by
          rw [Nat.choose_two_right]
          rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · have hmul : (m + m) * (m + m - 1) = 2 * (m * (m + m - 1)) := by ring
            omega
          · have hmul : (2 * m + 1) * (2 * m + 1 - 1) = 2 * ((2 * m + 1) * m) := by
              simp only [Nat.add_sub_cancel]; ring
            omega
        have hsq : n * (n - 1) = n ^ 2 - n := by
          rw [Nat.mul_sub_left_distrib, mul_one, sq]
        have hn_le : n ≤ n ^ 2 := by nlinarith
        have hbound : k₁ + k₂ ≤ n ^ 2 + 2 * n - 12 := by omega
        exact ⟨k₁ + k₂, ρ, hbound, hcob⟩

/-- Every integral curve `γ` of length `n ≥ 1` is orientably cobordant to a finite family of
`k ≤ n ^ 2 + 2 * n - 12` unit rhombi (covering `n = 1` vacuously since `IntegralCurve 1` is
empty). -/
theorem integralCurve_isOrientablyCobordantToRhombi_of_one_le {n : ℕ} (hn : 1 ≤ n)
    (γ : IntegralCurve n) :
    ∃ (k : ℕ) (ρ : Fin k → UnitRhombus),
      k ≤ n ^ 2 + 2 * n - 12 ∧ IsOrientablyCobordantToRhombi γ k ρ := by
  by_cases hn1 : n = 1
  · subst hn1; exact (isEmpty_integralCurve_one.false γ).elim
  · exact integralCurve_isOrientablyCobordantToRhombi (by omega) γ

/-- Every integral curve `γ` of length `n ≥ 3` is orientably cobordant to a family of exactly
`n ^ 2 + 2 * n - 12` unit rhombi. -/
theorem integralCurve_isOrientablyCobordantToRhombi_exact {n : ℕ} (hn : 3 ≤ n)
    (γ : IntegralCurve n) :
    ∃ ρ : Fin (n ^ 2 + 2 * n - 12) → UnitRhombus,
      IsOrientablyCobordantToRhombi γ (n ^ 2 + 2 * n - 12) ρ := by
  obtain ⟨k, ρ, hk, hcob⟩ := integralCurve_isOrientablyCobordantToRhombi (by omega : 2 ≤ n) γ
  exact IsOrientablyCobordantToRhombi.add_le hk hcob

end FiniteCobordismTheorem

end Papers.arxiv_2408_02517
