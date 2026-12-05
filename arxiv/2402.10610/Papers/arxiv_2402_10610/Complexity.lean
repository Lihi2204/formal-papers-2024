module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Clemens Eisenhofer, Michael Rawson, Laura
   Kovács, "Spanning Matrices via Satisfiability Solving", arXiv:2402.10610,
   https://arxiv.org/abs/2402.10610. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10610.Complexity.PolyTime
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Ring

/-!
# Complexity Bound: $\mathcal{E}_M \in \Sigma_2^P$ (`thm:complexity`, `main.tex:423-436`)

This module proves **Theorem (Complexity Bound)** (`thm:complexity`, Section 4.4,
`main.tex:423-435`) of Eisenhofer, Rawson, and Kovács, *Spanning Matrices via Satisfiability
Solving* (`arXiv:2402.10610`): the bounded matrix-encoding decision language
`MatrixEncodingLanguage` belongs to `Cslib.Complexity.SigmaP 2 encMatrixInstance` from
`CslibFrontier`.

## Main results

* `Papers.arxiv_2402_10610.isAlternatingVerifier_matrixSigma2`: exact alternating `∃ w₁ ∀ w₂`
  correctness of `matrixSigma2Verifier` for `MatrixEncodingLanguage`.
* `Papers.arxiv_2402_10610.matrixEncodingLanguage_mem_SigmaP_two`: **Theorem (Complexity
  Bound)** (`thm:complexity`, `main.tex:423-435`):
  `MatrixEncodingLanguage ∈ Cslib.Complexity.SigmaP 2 encMatrixInstance`.
-/

public section

namespace Papers.arxiv_2402_10610

open FirstOrder Language Turing.MultiTapeTM

private theorem poly1_bound (x : FlatFOProblem × ℕ) :
    let c := x.1.2.1.length
    let m := x.1.1.length
    let l := x.1.2.1.flatten.length
    let d := x.2
    let nSel := c * d
    let strideOcc := c * d * l
    let nNodes := c * d * m
    nSel + strideOcc * strideOcc + nNodes * nNodes + nNodes * nNodes ≤
      sigma2Poly1.eval (encMatrixInstance x).length := by
  obtain ⟨hmL, hcL, hlL, hdL⟩ := input_size_bounds x
  set L := (encMatrixInstance x).length
  have h1 : x.1.2.1.length * x.2 ≤ L * L := Nat.mul_le_mul hcL hdL
  have h2 : x.1.2.1.length * x.2 * x.1.2.1.flatten.length ≤ L * L * L :=
    Nat.mul_le_mul h1 hlL
  have h3 : x.1.2.1.length * x.2 * x.1.1.length ≤ L * L * L :=
    Nat.mul_le_mul h1 hmL
  have hL6 : L * L ≤ L ^ 6 := by
    cases L with
    | zero => simp
    | succ n =>
      calc (n + 1) * (n + 1) = (n + 1) ^ 2 := (sq _).symm
        _ ≤ (n + 1) ^ 6 := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
  have hL3sq : (L * L * L) * (L * L * L) = L ^ 6 := by ring
  have hconn : (x.1.2.1.length * x.2 * x.1.2.1.flatten.length) *
      (x.1.2.1.length * x.2 * x.1.2.1.flatten.length) ≤ L ^ 6 := by
    rw [← hL3sq]; exact Nat.mul_le_mul h2 h2
  have hmat : (x.1.2.1.length * x.2 * x.1.1.length) *
      (x.1.2.1.length * x.2 * x.1.1.length) ≤ L ^ 6 := by
    rw [← hL3sq]; exact Nat.mul_le_mul h3 h3
  rw [sigma2Poly1_eval]
  omega

private theorem poly2_bound (x : FlatFOProblem × ℕ) :
    x.1.2.1.length * x.2 * x.1.2.1.flatten.length ≤
      sigma2Poly2.eval (encMatrixInstance x).length := by
  obtain ⟨_, hcL, hlL, hdL⟩ := input_size_bounds x
  set L := (encMatrixInstance x).length
  have h1 : x.1.2.1.length * x.2 ≤ L * L := Nat.mul_le_mul hcL hdL
  have h2 : x.1.2.1.length * x.2 * x.1.2.1.flatten.length ≤ L * L * L :=
    Nat.mul_le_mul h1 hlL
  rw [sigma2Poly2_eval]
  have h3 : L * L * L = L ^ 3 := by ring
  omega

private theorem length_le_flatten {α : Type*} {ls : List (List α)} {i : ℕ} (hi : i < ls.length) :
    ls[i].length ≤ ls.flatten.length := by
  induction ls generalizing i with
  | nil => simp at hi
  | cons a rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem_cons_zero, List.flatten_cons, List.length_append]
      omega
    | succ j =>
      simp only [List.getElem_cons_succ, List.flatten_cons, List.length_append]
      have := ih (Nat.lt_of_succ_lt_succ hi)
      omega

private theorem checkWellFormed_iff_wellFormed (p : FlatFOProblem) :
    checkWellFormed p = true ↔ p.WellFormed := by
  rw [checkWellFormed_eq, flatFOProblem_wellFormed_iff]
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hlen, hnodes⟩, hcl⟩
    refine ⟨hlen, fun i hi hf j hj ↦ ?_, hcl⟩
    have hnd := hnodes i hi
    have hget : p.1.getD i (false, 0, []) = p.1[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget] at hnd
    rcases hnd with hfalse | hall
    · simp [hf] at hfalse
    · exact hall j hj
  · rintro ⟨hlen, hnodes, hcl⟩
    refine ⟨⟨hlen, fun i hi ↦ ?_⟩, hcl⟩
    have hget : p.1.getD i (false, 0, []) = p.1[i] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
    rw [hget]
    cases hf : p.1[i].1 with
    | false => exact Or.inl rfl
    | true => exact Or.inr (hnodes i hi hf)

/-- Exact specification of `matrixSigma2Verifier` as an alternating `∃ w₁ ∀ w₂` verifier for
`MatrixEncodingLanguage`. -/
theorem isAlternatingVerifier_matrixSigma2 :
    Cslib.Complexity.IsAlternatingVerifier encMatrixInstance true [sigma2Poly1, sigma2Poly2]
      matrixSigma2Verifier MatrixEncodingLanguage := by
  intro x
  rcases x with ⟨p, d⟩
  rw [mem_matrixEncodingLanguage_iff]
  simp only [Cslib.Complexity.Alternation, List.map_cons, List.map_nil, List.append_nil]
  set L := (encMatrixInstance (p, d)).length
  set L1 := sigma2Poly1.eval L
  set L2 := sigma2Poly2.eval L
  set c := p.2.1.length
  set m := p.1.length
  set l := p.2.1.flatten.length
  set nSel := c * d
  set strideOcc := c * d * l
  set nConn := strideOcc * strideOcc
  set nNodes := c * d * m
  set nMat := nNodes * nNodes
  set offR := nSel + nConn
  set offO := offR + nMat
  have hL1 : nSel + nConn + nMat + nMat ≤ L1 := poly1_bound (p, d)
  have hL2 : strideOcc ≤ L2 := poly2_bound (p, d)
  have hclLen : (ofFlat p).clauses.length = c := ofFlat_clauses_length p
  have htake_drop : ∀ (w₁ w₂ : List Bool), w₁.length = L1 →
      matrixSigma2Verifier ((p, d), w₁ ++ w₂) =
        (checkExistentialPart (p, d) w₁ &&
          (!isValidPathBits (p, d) w₁ w₂ || isClosedPathBits (p, d) w₁ w₂)) := fun w₁ w₂ hw₁ ↦
    matrixSigma2Verifier_append (p, d) w₁ w₂ hw₁
  constructor
  · -- `(⇒)`: From `WellFormed p` and a model `val` of $\mathcal{E}_M$, build `w₁`!
    rintro ⟨hwf, val, hmod⟩
    let connFn (c₁ k₁ pos₁ c₂ k₂ pos₂ : ℕ) : Bool :=
      if h : c₁ < c ∧ k₁ < d ∧ c₂ < c ∧ k₂ < d then
        if hp : pos₁ < p.2.1[c₁].length ∧ pos₂ < p.2.1[c₂].length then
          val (.conn
            ⟨⟨c₁, by omega⟩, ⟨k₁, h.2.1⟩,
              ⟨pos₁, by rw [ofFlat_clause_length p ⟨c₁, by omega⟩]; exact hp.1⟩⟩
            ⟨⟨c₂, by omega⟩, ⟨k₂, h.2.2.2⟩,
              ⟨pos₂, by rw [ofFlat_clause_length p ⟨c₂, by omega⟩]; exact hp.2⟩⟩)
        else false
      else false
    have hunif : ∃ σ : (ofFlat p).CopyVar → NatLang.Term (ofFlat p).CopyVar,
        ∀ u v : BoundedLitOcc (ofFlat p) d,
          connFn u.clauseIdx.val u.copyIdx.val u.pos.val
                 v.clauseIdx.val v.copyIdx.val v.pos.val = true →
            (((ofFlat p).occLiteral u.toLitOcc).subst σ).IsDual
              (((ofFlat p).occLiteral v.toLitOcc).subst σ) := by
      obtain ⟨σ, hσ⟩ := hmod.unifiable
      refine ⟨σ, fun u v hc ↦ hσ u v ?_⟩
      have h1 : u.clauseIdx.val < c := by have := u.clauseIdx.isLt; omega
      have h2 : u.copyIdx.val < d := u.copyIdx.isLt
      have h3 : v.clauseIdx.val < c := by have := v.clauseIdx.isLt; omega
      have h4 : v.copyIdx.val < d := v.copyIdx.isLt
      have hp1 : u.pos.val < p.2.1[u.clauseIdx.val].length :=
        lt_of_lt_of_eq u.pos.isLt (ofFlat_clause_length p u.clauseIdx)
      have hp2 : v.pos.val < p.2.1[v.clauseIdx.val].length :=
        lt_of_lt_of_eq v.pos.isLt (ofFlat_clause_length p v.clauseIdx)
      simpa [connFn, h1, h2, h3, h4, hp1, hp2] using hc
    obtain ⟨R, O, hcert⟩ := (dagUnif_iff_unifiable hwf d connFn).mpr hunif
    let bitAt (idx : ℕ) : Bool :=
      if idx < nSel then
        if hd : 0 < d then
          let cIdx := idx / d
          let k := idx % d
          if hc : cIdx < c then
            val (.sel ⟨cIdx, by omega⟩ ⟨k, Nat.mod_lt _ hd⟩)
          else false
        else false
      else if idx < offR then
        if 0 < strideOcc then
          let rel := idx - nSel
          let u := rel / strideOcc
          let v := rel % strideOcc
          if 0 < l ∧ 0 < d then
            let slot1 := u / l
            let pos1 := u % l
            let c1 := slot1 / d
            let k1 := slot1 % d
            let slot2 := v / l
            let pos2 := v % l
            let c2 := slot2 / d
            let k2 := slot2 % d
            connFn c1 k1 pos1 c2 k2 pos2
          else false
        else false
      else if idx < offO then
        if 0 < nNodes then
          let rel := idx - offR
          R (rel / nNodes) (rel % nNodes)
        else false
      else if idx < offO + nMat then
        if 0 < nNodes then
          let rel := idx - offO
          O (rel / nNodes) (rel % nNodes)
        else false
      else false
    let w₁ : List Bool := (List.range L1).map bitAt
    have hw₁len : w₁.length = L1 := by simp [w₁]
    have hw₁_getD : ∀ idx < L1, w₁.getD idx false = bitAt idx := by
      intro idx hidx
      simp [w₁, List.getD_eq_getElem?_getD, hidx]
    have hsel_w₁ : ∀ cIdx (hc : cIdx < c) k (hk : k < d),
        w₁.getD (cIdx * d + k) false = val (.sel ⟨cIdx, by omega⟩ ⟨k, hk⟩) := by
      intro cIdx hc k hk
      have hidx : cIdx * d + k < nSel := by
        calc cIdx * d + k < cIdx * d + d := Nat.add_lt_add_left hk _
          _ = (cIdx + 1) * d := by rw [Nat.succ_mul]
          _ ≤ c * d := Nat.mul_le_mul_right d hc
      rw [hw₁_getD _ (by omega)]
      have hdpos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hk
      have hdiv : (cIdx * d + k) / d = cIdx := by
        rw [Nat.mul_comm cIdx d, Nat.mul_add_div hdpos, Nat.div_eq_of_lt hk, Nat.add_zero]
      have hmod : (cIdx * d + k) % d = k := by
        simp [Nat.add_mod, Nat.mul_mod_left, Nat.mod_eq_of_lt hk]
      simp [bitAt, hidx, hdpos, hdiv, hmod, hc]
    have hconn_w₁ : ∀ c₁ (hc₁ : c₁ < c) k₁ (hk₁ : k₁ < d) pos₁ (hp₁ : pos₁ < p.2.1[c₁].length)
        c₂ (hc₂ : c₂ < c) k₂ (hk₂ : k₂ < d) pos₂ (hp₂ : pos₂ < p.2.1[c₂].length),
        w₁.getD (nSel + ((c₁ * d + k₁) * l + pos₁) * strideOcc +
          ((c₂ * d + k₂) * l + pos₂)) false = connFn c₁ k₁ pos₁ c₂ k₂ pos₂ := by
      intro c₁ hc₁ k₁ hk₁ pos₁ hp₁ c₂ hc₂ k₂ hk₂ pos₂ hp₂
      have hl1 : pos₁ < l := lt_of_lt_of_le hp₁ (length_le_flatten hc₁)
      have hl2 : pos₂ < l := lt_of_lt_of_le hp₂ (length_le_flatten hc₂)
      have hu : (c₁ * d + k₁) * l + pos₁ < strideOcc := flatNodeIndex_lt hc₁ hk₁ hl1
      have hv : (c₂ * d + k₂) * l + pos₂ < strideOcc := flatNodeIndex_lt hc₂ hk₂ hl2
      have hstpos : 0 < strideOcc := Nat.lt_of_le_of_lt (Nat.zero_le _) hu
      have hlpos : 0 < l := Nat.lt_of_le_of_lt (Nat.zero_le _) hl1
      have hdpos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hk₁
      have hrel : ((c₁ * d + k₁) * l + pos₁) * strideOcc +
          ((c₂ * d + k₂) * l + pos₂) < nConn := by
        calc _ < ((c₁ * d + k₁) * l + pos₁) * strideOcc + strideOcc := Nat.add_lt_add_left hv _
          _ = ((c₁ * d + k₁) * l + pos₁ + 1) * strideOcc := by rw [Nat.succ_mul]
          _ ≤ strideOcc * strideOcc := Nat.mul_le_mul_right strideOcc hu
      have hidx : nSel + ((c₁ * d + k₁) * l + pos₁) * strideOcc +
          ((c₂ * d + k₂) * l + pos₂) < offR := by omega
      have hge : ¬ (nSel + ((c₁ * d + k₁) * l + pos₁) * strideOcc +
          ((c₂ * d + k₂) * l + pos₂) < nSel) := by omega
      rw [hw₁_getD _ (by omega)]
      simp only [bitAt, hge, ↓reduceIte, hidx, hstpos, hlpos, hdpos, and_self]
      have hsub : nSel + ((c₁ * d + k₁) * l + pos₁) * strideOcc +
          ((c₂ * d + k₂) * l + pos₂) - nSel =
          ((c₁ * d + k₁) * l + pos₁) * strideOcc + ((c₂ * d + k₂) * l + pos₂) := by omega
      rw [hsub]
      have hdiv1 : (((c₁ * d + k₁) * l + pos₁) * strideOcc +
          ((c₂ * d + k₂) * l + pos₂)) / strideOcc = (c₁ * d + k₁) * l + pos₁ := by
        rw [Nat.mul_comm _ strideOcc, Nat.mul_add_div hstpos, Nat.div_eq_of_lt hv, Nat.add_zero]
      have hmod1 : (((c₁ * d + k₁) * l + pos₁) * strideOcc +
          ((c₂ * d + k₂) * l + pos₂)) % strideOcc = (c₂ * d + k₂) * l + pos₂ := by
        rw [Nat.mul_comm _ strideOcc, Nat.mul_add_mod, Nat.mod_eq_of_lt hv]
      have hu_d : ((c₁ * d + k₁) * l + pos₁) / l = c₁ * d + k₁ := by
        rw [Nat.mul_comm _ l, Nat.mul_add_div hlpos, Nat.div_eq_of_lt hl1, Nat.add_zero]
      have hu_m : ((c₁ * d + k₁) * l + pos₁) % l = pos₁ := by
        rw [Nat.mul_comm _ l, Nat.mul_add_mod, Nat.mod_eq_of_lt hl1]
      have hv_d : ((c₂ * d + k₂) * l + pos₂) / l = c₂ * d + k₂ := by
        rw [Nat.mul_comm _ l, Nat.mul_add_div hlpos, Nat.div_eq_of_lt hl2, Nat.add_zero]
      have hv_m : ((c₂ * d + k₂) * l + pos₂) % l = pos₂ := by
        rw [Nat.mul_comm _ l, Nat.mul_add_mod, Nat.mod_eq_of_lt hl2]
      have hc1_d : (c₁ * d + k₁) / d = c₁ := by
        rw [Nat.mul_comm c₁ d, Nat.mul_add_div hdpos, Nat.div_eq_of_lt hk₁, Nat.add_zero]
      have hk1_m : (c₁ * d + k₁) % d = k₁ := by
        rw [Nat.mul_comm c₁ d, Nat.mul_add_mod, Nat.mod_eq_of_lt hk₁]
      have hc2_d : (c₂ * d + k₂) / d = c₂ := by
        rw [Nat.mul_comm c₂ d, Nat.mul_add_div hdpos, Nat.div_eq_of_lt hk₂, Nat.add_zero]
      have hk2_m : (c₂ * d + k₂) % d = k₂ := by
        rw [Nat.mul_comm c₂ d, Nat.mul_add_mod, Nat.mod_eq_of_lt hk₂]
      simp [hdiv1, hmod1, hu_d, hu_m, hv_d, hv_m, hc1_d, hk1_m, hc2_d, hk2_m]
    have hR_w₁ : ∀ a < nNodes, ∀ b < nNodes,
        w₁.getD (offR + a * nNodes + b) false = R a b := by
      intro a ha b hb
      have hn : 0 < nNodes := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
      have hrel : a * nNodes + b < nMat := by
        calc a * nNodes + b < a * nNodes + nNodes := Nat.add_lt_add_left hb _
          _ = (a + 1) * nNodes := by rw [Nat.succ_mul]
          _ ≤ nNodes * nNodes := Nat.mul_le_mul_right nNodes ha
      rw [hw₁_getD _ (by omega)]
      have h1 : ¬ (offR + a * nNodes + b < nSel) := by omega
      have h2 : ¬ (offR + a * nNodes + b < offR) := by omega
      have h3 : offR + a * nNodes + b < offO := by omega
      simp only [bitAt, h1, h2, h3, hn, ↓reduceIte]
      have hsub : offR + a * nNodes + b - offR = a * nNodes + b := by omega
      rw [hsub, Nat.mul_comm a nNodes, Nat.mul_add_div hn, Nat.div_eq_of_lt hb, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    have hO_w₁ : ∀ a < nNodes, ∀ b < nNodes,
        w₁.getD (offO + a * nNodes + b) false = O a b := by
      intro a ha b hb
      have hn : 0 < nNodes := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
      have hrel : a * nNodes + b < nMat := by
        calc a * nNodes + b < a * nNodes + nNodes := Nat.add_lt_add_left hb _
          _ = (a + 1) * nNodes := by rw [Nat.succ_mul]
          _ ≤ nNodes * nNodes := Nat.mul_le_mul_right nNodes ha
      rw [hw₁_getD _ (by omega)]
      have h1 : ¬ (offO + a * nNodes + b < nSel) := by omega
      have h2 : ¬ (offO + a * nNodes + b < offR) := by omega
      have h3 : ¬ (offO + a * nNodes + b < offO) := by omega
      have h4 : offO + a * nNodes + b < offO + nMat := by omega
      simp only [bitAt, h1, h2, h3, h4, hn, ↓reduceIte]
      have hsub : offO + a * nNodes + b - offO = a * nNodes + b := by omega
      rw [hsub, Nat.mul_comm a nNodes, Nat.mul_add_div hn, Nat.div_eq_of_lt hb, Nat.add_zero,
        Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    have hexist : checkExistentialPart (p, d) w₁ = true := by
      obtain ⟨cS, hdPos, hscS, hselS⟩ := hmod.start
      have hwfB : checkWellFormed p = true := (checkWellFormed_iff_wellFormed p).mpr hwf
      have hcnt_le : ((List.range nSel).countP fun idx ↦ w₁.getD idx false) ≤ d := by
        have hbij : ((List.range nSel).countP fun idx ↦ w₁.getD idx false) =
            (selectedMatrix val).card := by
          rw [List.countP_eq_length_filter]
          have hnodup : ((List.range nSel).filter fun idx ↦ w₁.getD idx false).Nodup :=
            List.Nodup.filter _ List.nodup_range
          rw [← List.toFinset_card_of_nodup hnodup]
          refine Finset.card_bij
            (fun idx hidx ↦
              have hlt : idx < nSel := by
                simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hidx
                exact hidx.1
              have hcd : idx / d < c := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hlt)
              (⟨idx / d, by omega⟩, idx % d)) ?_ ?_ ?_
          · intro idx hidx
            simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hidx
            have hcd : idx / d < c := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx.1)
            have hmod' : idx % d < d := Nat.mod_lt _ hdPos
            rw [mem_selectedMatrix_iff]
            refine ⟨hmod', ?_⟩
            have hre : idx / d * d + idx % d = idx := by
              rw [Nat.mul_comm]; exact Nat.div_add_mod idx d
            rw [← hsel_w₁ (idx / d) hcd (idx % d) hmod', hre]
            exact hidx.2
          · intro a ha b hb hab
            simp only [Prod.mk.injEq, Fin.mk.injEq] at hab
            have h1 : a = a / d * d + a % d := by
              rw [Nat.mul_comm]; exact (Nat.div_add_mod a d).symm
            have h2 : b = b / d * d + b % d := by
              rw [Nat.mul_comm]; exact (Nat.div_add_mod b d).symm
            rw [h1, h2, hab.1, hab.2]
          · intro inst hinst
            obtain ⟨hk, hval⟩ := mem_selectedMatrix_iff.mp hinst
            have hc : inst.1.val < c := by have := inst.1.isLt; omega
            have hidx : inst.1.val * d + inst.2 < nSel := by
              calc _ < inst.1.val * d + d := Nat.add_lt_add_left hk _
                _ = (inst.1.val + 1) * d := by rw [Nat.succ_mul]
                _ ≤ c * d := Nat.mul_le_mul_right d hc
            refine ⟨inst.1.val * d + inst.2, ?_, ?_⟩
            · simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
              exact ⟨hidx, by rw [hsel_w₁ _ hc _ hk]; exact hval⟩
            · have hdiv : (inst.1.val * d + inst.2) / d = inst.1.val := by
                rw [Nat.mul_comm inst.1.val d, Nat.mul_add_div hdPos, Nat.div_eq_of_lt hk,
                  Nat.add_zero]
              have hmod' : (inst.1.val * d + inst.2) % d = inst.2 := by
                rw [Nat.mul_comm inst.1.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
              ext <;> simp [hdiv, hmod']
        rw [hbij]
        exact hmod.depthBound
      apply (checkExistentialPart_eq_true_iff (p, d) w₁).mpr
      dsimp only
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwfB, hdPos⟩, ?_⟩, hcnt_le⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
        ?_⟩, ?_⟩
      · refine ⟨cS.val, by have := cS.isLt; omega, ?_, ?_⟩
        · simpa [ofFlat_isStart] using hscS
        · rw [hsel_w₁ cS.val (by have := cS.isLt; omega) 0 hdPos]
          exact hselS
      · intro c₁ hc₁ k₁ hk₁
        rw [hsel_w₁ c₁ hc₁ k₁ hk₁]
        cases hsel1 : val (.sel ⟨c₁, by omega⟩ ⟨k₁, hk₁⟩) with
        | false => exact Or.inl rfl
        | true =>
          refine Or.inr fun pos₁ hp₁ ↦ ?_
          have hget1 : p.2.1.getD c₁ [] = p.2.1[c₁] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc₁]
          rw [hget1] at hp₁
          obtain ⟨⟨c₂v, hc₂v⟩, ⟨k₂v, hk₂v⟩, ⟨pos₂v, hpos₂v⟩, hne, hsel2, hconn⟩ :=
            hmod.connect ⟨c₁, by omega⟩ ⟨k₁, hk₁⟩
              ⟨pos₁, by rw [ofFlat_clause_length p ⟨c₁, by omega⟩]; exact hp₁⟩ hsel1
          have hc₂ : c₂v < c := by omega
          have hp₂ : pos₂v < p.2.1[c₂v].length :=
            lt_of_lt_of_eq hpos₂v (ofFlat_clause_length p ⟨c₂v, hc₂v⟩)
          refine ⟨c₂v, hc₂, k₂v, hk₂v, ⟨?_, ?_⟩, pos₂v, ?_, ?_⟩
          · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
            by_contra hnot
            push Not at hnot
            apply hne
            exact Prod.ext (Fin.ext hnot.1) hnot.2
          · rw [hsel_w₁ c₂v hc₂ k₂v hk₂v]; exact hsel2
          · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc₂] using hp₂
          · rw [hconn_w₁ c₁ hc₁ k₁ hk₁ pos₁ hp₁ c₂v hc₂ k₂v hk₂v pos₂v hp₂,
              hconn_w₁ c₂v hc₂ k₂v hk₂v pos₂v hp₂ c₁ hc₁ k₁ hk₁ pos₁ hp₁]
            have hc₁' : c₁ < c := hc₁
            rcases hconn with h | h
            · refine Or.inl ?_
              simp only [connFn, hc₁', hk₁, hc₂, hk₂v, hp₁, hp₂, and_self, ↓reduceDIte]
              exact h
            · refine Or.inr ?_
              simp only [connFn, hc₁', hk₁, hc₂, hk₂v, hp₁, hp₂, and_self, ↓reduceDIte]
              exact h
      · intro a ha; rw [hR_w₁ a ha a ha]; exact hcert.refl a ha
      · intro a ha b hb
        rw [hR_w₁ a ha b hb, hR_w₁ b hb a ha]
        cases h : R a b with
        | false => exact Or.inl rfl
        | true => exact Or.inr (hcert.symm a ha b hb h)
      · intro a ha b hb z hz
        rw [hR_w₁ a ha b hb, hR_w₁ b hb z hz, hR_w₁ a ha z hz]
        cases h1 : R a b <;> cases h2 : R b z
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (hcert.trans a ha b hb z hz h1 h2)
      · intro cIdx hc k hk i₁ hi₁ i₂ hi₂
        have hg1 : p.1.getD i₁ (false, 0, []) = p.1[i₁] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁]
        have hg2 : p.1.getD i₂ (false, 0, []) = p.1[i₂] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]
        rw [hg1, hg2, hR_w₁ _ (flatNodeIndex_lt hc hk hi₁) _ (flatNodeIndex_lt hc hk hi₂)]
        by_cases hcond : (!p.1[i₁].1 && !p.1[i₂].1 && (p.1[i₁].2.1 == p.1[i₂].2.1)) = true
        · simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
          exact Or.inr (hcert.varEq cIdx hc k hk i₁ hi₁ i₂ hi₂ hcond.1.1 hcond.1.2 hcond.2)
        · exact Or.inl (Bool.eq_false_iff.mpr hcond)
      · intro c₁ hc₁ k₁ hk₁ i₁ hi₁ c₂ hc₂ k₂ hk₂ i₂ hi₂
        have hg1 : p.1.getD i₁ (false, 0, []) = p.1[i₁] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁]
        have hg2 : p.1.getD i₂ (false, 0, []) = p.1[i₂] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]
        rw [hg1, hg2, hR_w₁ _ (flatNodeIndex_lt hc₁ hk₁ hi₁) _ (flatNodeIndex_lt hc₂ hk₂ hi₂)]
        by_cases hcond : (R (flatNodeIndex d m c₁ k₁ i₁) (flatNodeIndex d m c₂ k₂ i₂) &&
            p.1[i₁].1 && p.1[i₂].1) = true
        · simp only [Bool.and_eq_true] at hcond
          obtain ⟨hsym, hlen, hargs⟩ := hcert.decomp c₁ hc₁ k₁ hk₁ i₁ hi₁ c₂ hc₂ k₂ hk₂ i₂ hi₂
            hcond.1.1 hcond.1.2 hcond.2
          refine Or.inr ⟨⟨hsym, hlen⟩, fun t ht ↦ ?_⟩
          have ht2 : t < p.1[i₂].2.2.length := by omega
          have hgt1 : p.1[i₁].2.2.getD t 0 = p.1[i₁].2.2[t] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
          have hgt2 : p.1[i₂].2.2.getD t 0 = p.1[i₂].2.2[t] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2]
          have hwf' := (flatFOProblem_wellFormed_iff p).mp hwf
          have hj1 := hwf'.2.1 i₁ hi₁ hcond.1.2 _ (List.getElem_mem ht)
          have hj2 := hwf'.2.1 i₂ hi₂ hcond.2 _ (List.getElem_mem ht2)
          rw [hgt1, hgt2, hR_w₁ _ (flatNodeIndex_lt hc₁ hk₁ (lt_trans hj1 hi₁)) _
            (flatNodeIndex_lt hc₂ hk₂ (lt_trans hj2 hi₂))]
          exact hargs t ht ht2
        · exact Or.inl (Bool.eq_false_iff.mpr hcond)
      · intro a ha; rw [hO_w₁ a ha a ha]; exact hcert.irrefl a ha
      · intro a ha b hb z hz
        rw [hO_w₁ a ha b hb, hO_w₁ b hb z hz, hO_w₁ a ha z hz]
        cases h1 : O a b <;> cases h2 : O b z
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inl rfl
        · exact Or.inr (hcert.otrans a ha b hb z hz h1 h2)
      · intro a ha c₂ hc₂ k₂ hk₂ i₂ hi₂
        have hg2 : p.1.getD i₂ (false, 0, []) = p.1[i₂] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]
        rw [hg2, hR_w₁ a ha _ (flatNodeIndex_lt hc₂ hk₂ hi₂)]
        by_cases hcond : (R a (flatNodeIndex d m c₂ k₂ i₂) && p.1[i₂].1) = true
        · simp only [Bool.and_eq_true] at hcond
          refine Or.inr fun j hj ↦ ?_
          have hjlt := ((flatFOProblem_wellFormed_iff p).mp hwf).2.1 i₂ hi₂ hcond.2 j hj
          rw [hO_w₁ a ha _ (flatNodeIndex_lt hc₂ hk₂ (lt_trans hjlt hi₂))]
          exact hcert.childLt a ha c₂ hc₂ k₂ hk₂ i₂ hi₂ hcond.1 hcond.2 j hj
        · exact Or.inl (Bool.eq_false_iff.mpr hcond)
      · intro c₁ hc₁ k₁ hk₁ pos₁ hp₁ c₂ hc₂ k₂ hk₂ pos₂ hp₂
        have hg1 : p.2.1.getD c₁ [] = p.2.1[c₁] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc₁]
        have hg2 : p.2.1.getD c₂ [] = p.2.1[c₂] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc₂]
        rw [hg1] at hp₁; rw [hg2] at hp₂
        rw [hconn_w₁ c₁ hc₁ k₁ hk₁ pos₁ hp₁ c₂ hc₂ k₂ hk₂ pos₂ hp₂]
        cases hc : connFn c₁ k₁ pos₁ c₂ k₂ pos₂ with
        | false => exact Or.inl rfl
        | true =>
          obtain ⟨hpos, hrel, hlen, hargs⟩ :=
            hcert.connCompat c₁ hc₁ k₁ hk₁ pos₁ hp₁ c₂ hc₂ k₂ hk₂ pos₂ hp₂ hc
          have hgl1 : (p.2.1.getD c₁ []).getD pos₁ (false, 0, []) = p.2.1[c₁][pos₁] := by
            rw [hg1]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₁]
          have hgl2 : (p.2.1.getD c₂ []).getD pos₂ (false, 0, []) = p.2.1[c₂][pos₂] := by
            rw [hg2]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₂]
          rw [hgl1, hgl2]
          refine Or.inr ⟨⟨⟨hpos, hrel⟩, hlen⟩, fun t ht ↦ ?_⟩
          have ht2 : t < p.2.1[c₂][pos₂].2.2.length := by omega
          have hgt1 : p.2.1[c₁][pos₁].2.2.getD t 0 = p.2.1[c₁][pos₁].2.2[t] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]
          have hgt2 : p.2.1[c₂][pos₂].2.2.getD t 0 = p.2.1[c₂][pos₂].2.2[t] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht2]
          have hwf' := (flatFOProblem_wellFormed_iff p).mp hwf
          have hj1 := hwf'.2.2 _ (List.getElem_mem hc₁) _ (List.getElem_mem hp₁) _
            (List.getElem_mem ht)
          have hj2 := hwf'.2.2 _ (List.getElem_mem hc₂) _ (List.getElem_mem hp₂) _
            (List.getElem_mem ht2)
          rw [hgt1, hgt2, hR_w₁ _ (flatNodeIndex_lt hc₁ hk₁ hj1) _ (flatNodeIndex_lt hc₂ hk₂ hj2)]
          exact hargs t ht ht2
    refine ⟨w₁, hw₁len, fun w₂ _ ↦ ?_⟩
    rw [htake_drop w₁ w₂ hw₁len, hexist, Bool.true_and]
    cases hvp : isValidPathBits (p, d) w₁ w₂ with
    | false => simp
    | true =>
      simp only [Bool.not_true, Bool.false_or]
      have hexPos : ∀ inst ∈ selectedMatrix val,
          ∃ pos : Fin ((ofFlat p).clauses[inst.1]).length,
            w₂.getD ((inst.1.val * d + inst.2) * l + pos.val) false = true := by
        intro inst hinst
        obtain ⟨hk, hsel⟩ := mem_selectedMatrix_iff.mp hinst
        have hc : inst.1.val < c := by have := inst.1.isLt; omega
        have hvp' := (isValidPathBits_eq_true_iff (p, d) w₁ w₂).mp hvp
        dsimp only at hvp'
        have hcnt := hvp' inst.1.val hc inst.2 hk
        rw [hsel_w₁ inst.1.val hc inst.2 hk, hsel] at hcnt
        rcases hcnt with hfalse | heq1
        · simp at hfalse
        · have heq1' : (List.range (p.2.1.getD inst.1.val []).length).countP
              (fun pos ↦ w₂.getD ((inst.1.val * d + inst.2) * l + pos) false) = 1 := heq1
          have hpos_cnt : 0 < (List.range (p.2.1.getD inst.1.val []).length).countP
              (fun pos ↦ w₂.getD ((inst.1.val * d + inst.2) * l + pos) false) := by omega
          obtain ⟨pos, hposMem, hposTrue⟩ := List.countP_pos_iff.mp hpos_cnt
          have hpLt : pos < p.2.1[inst.1.val].length := by
            simpa [List.mem_range, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
              using hposMem
          exact ⟨⟨pos, by rw [ofFlat_clause_length]; exact hpLt⟩, hposTrue⟩
      let path : (ofFlat p).MatrixPath (selectedMatrix val) :=
        fun inst hinst ↦ Classical.choose (hexPos inst hinst)
      have hpathTrue : ∀ inst hinst,
          w₂.getD ((inst.1.val * d + inst.2) * l + (path inst hinst).val) false = true :=
        fun inst hinst ↦ Classical.choose_spec (hexPos inst hinst)
      obtain ⟨i₁, h₁, i₂, h₂, hne, hconn⟩ :=
        (FOProblem.isClosedPath_iff _ _ _ _).mp (hmod.noOpenPath path)
      obtain ⟨hk₁, hsel₁⟩ := mem_selectedMatrix_iff.mp h₁
      obtain ⟨hk₂, hsel₂⟩ := mem_selectedMatrix_iff.mp h₂
      have hc₁ : i₁.1.val < c := by have := i₁.1.isLt; omega
      have hc₂ : i₂.1.val < c := by have := i₂.1.isLt; omega
      have hp₁ : (path i₁ h₁).val < p.2.1[i₁.1.val].length :=
        lt_of_lt_of_eq (path i₁ h₁).isLt (ofFlat_clause_length p i₁.1)
      have hp₂ : (path i₂ h₂).val < p.2.1[i₂.1.val].length :=
        lt_of_lt_of_eq (path i₂ h₂).isLt (ofFlat_clause_length p i₂.1)
      rw [isClosedPathBits_eq_true_iff]
      dsimp only
      refine ⟨i₁.1.val, hc₁, i₁.2, hk₁, ?_, (path i₁ h₁).val, ?_, hpathTrue i₁ h₁,
        i₂.1.val, hc₂, i₂.2, hk₂, ⟨?_, ?_⟩, (path i₂ h₂).val, ?_, hpathTrue i₂ h₂, ?_⟩
      · rw [hsel_w₁ _ hc₁ _ hk₁]; exact hsel₁
      · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc₁] using hp₁
      · simp only [Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        by_contra hnot
        push Not at hnot
        apply hne
        exact Prod.ext (Fin.ext hnot.1) hnot.2
      · rw [hsel_w₁ _ hc₂ _ hk₂]; exact hsel₂
      · simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc₂] using hp₂
      · rw [hconn_w₁ i₁.1.val hc₁ i₁.2 hk₁ (path i₁ h₁).val hp₁
            i₂.1.val hc₂ i₂.2 hk₂ (path i₂ h₂).val hp₂,
          hconn_w₁ i₂.1.val hc₂ i₂.2 hk₂ (path i₂ h₂).val hp₂
            i₁.1.val hc₁ i₁.2 hk₁ (path i₁ h₁).val hp₁]
        rcases (FOProblem.connected_iff _ _ _ _).mp hconn with hmem | hmem
        · obtain ⟨u, v, hvu, _, _, _, heq⟩ := mem_selectedConns_iff.mp hmem
          have huEq : u = ⟨i₁.1, ⟨i₁.2, hk₁⟩, path i₁ h₁⟩ := by
            have h1' := congrArg Prod.fst heq
            rcases u with ⟨uc, uk, up⟩
            rw [BoundedLitOcc.toLitOcc_eq] at h1'
            simp only [FOProblem.LitOcc.mk.injEq] at h1'
            rcases h1' with ⟨hiEq, hpEq⟩
            rcases Prod.mk.inj hiEq with ⟨rfl, hkEq⟩
            have hkFin : uk = ⟨i₁.2, hk₁⟩ := Fin.ext hkEq
            subst hkFin
            simpa using hpEq
          have hvEq : v = ⟨i₂.1, ⟨i₂.2, hk₂⟩, path i₂ h₂⟩ := by
            have h2' : v.toLitOcc = ⟨i₂, path i₂ h₂⟩ := congrArg Prod.snd heq
            rcases v with ⟨vc, vk, vp⟩
            rw [BoundedLitOcc.toLitOcc_eq] at h2'
            simp only [FOProblem.LitOcc.mk.injEq] at h2'
            rcases h2' with ⟨hiEq, hpEq⟩
            rcases Prod.mk.inj hiEq with ⟨rfl, hkEq⟩
            have hkFin : vk = ⟨i₂.2, hk₂⟩ := Fin.ext hkEq
            subst hkFin
            simpa using hpEq
          subst huEq; subst hvEq
          refine Or.inl ?_
          simp only [connFn, hc₁, hk₁, hc₂, hk₂, hp₁, hp₂, and_self, ↓reduceDIte]
          exact hvu
        · obtain ⟨u, v, hvu, _, _, _, heq⟩ := mem_selectedConns_iff.mp hmem
          have huEq : u = ⟨i₂.1, ⟨i₂.2, hk₂⟩, path i₂ h₂⟩ := by
            have h1' : u.toLitOcc = ⟨i₂, path i₂ h₂⟩ := congrArg Prod.fst heq
            rcases u with ⟨uc, uk, up⟩
            rw [BoundedLitOcc.toLitOcc_eq] at h1'
            simp only [FOProblem.LitOcc.mk.injEq] at h1'
            rcases h1' with ⟨hiEq, hpEq⟩
            rcases Prod.mk.inj hiEq with ⟨rfl, hkEq⟩
            have hkFin : uk = ⟨i₂.2, hk₂⟩ := Fin.ext hkEq
            subst hkFin
            simpa using hpEq
          have hvEq : v = ⟨i₁.1, ⟨i₁.2, hk₁⟩, path i₁ h₁⟩ := by
            have h2' : v.toLitOcc = ⟨i₁, path i₁ h₁⟩ := congrArg Prod.snd heq
            rcases v with ⟨vc, vk, vp⟩
            rw [BoundedLitOcc.toLitOcc_eq] at h2'
            simp only [FOProblem.LitOcc.mk.injEq] at h2'
            rcases h2' with ⟨hiEq, hpEq⟩
            rcases Prod.mk.inj hiEq with ⟨rfl, hkEq⟩
            have hkFin : vk = ⟨i₁.2, hk₁⟩ := Fin.ext hkEq
            subst hkFin
            simpa using hpEq
          subst huEq; subst hvEq
          refine Or.inr ?_
          simp only [connFn, hc₁, hk₁, hc₂, hk₂, hp₁, hp₂, and_self, ↓reduceDIte]
          exact hvu
  · -- `(⇐)`: From `w₁` satisfying `∀ w₂`, reconstruct `val : MatrixVar (ofFlat p) d → Bool`!
    rintro ⟨w₁, hw₁len, hall⟩
    have hdummy := hall (List.replicate L2 false) (by simp)
    rw [htake_drop w₁ _ hw₁len, Bool.and_eq_true] at hdummy
    have hexist := (checkExistentialPart_eq_true_iff (p, d) w₁).mp hdummy.1
    dsimp only at hexist
    rcases hexist with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hwfB, hdPos⟩, hstartB⟩, hdepthB⟩, hconnB⟩,
      hRreflB⟩, hRsymmB⟩, hRtransB⟩, hVarEqB⟩, hDecompB⟩, hOirreflB⟩, hOtransB⟩, hChildB⟩,
      hCompatB⟩
    have hwf : p.WellFormed := (checkWellFormed_iff_wellFormed p).mp hwfB
    let selBit (cIdx k : ℕ) : Bool := w₁.getD (cIdx * d + k) false
    let connBit (c₁ k₁ pos₁ c₂ k₂ pos₂ : ℕ) : Bool :=
      w₁.getD (nSel + ((c₁ * d + k₁) * l + pos₁) * strideOcc +
        ((c₂ * d + k₂) * l + pos₂)) false
    let rBit (a b : ℕ) : Bool := w₁.getD (offR + a * nNodes + b) false
    let oBit (a b : ℕ) : Bool := w₁.getD (offO + a * nNodes + b) false
    let val : MatrixVar (ofFlat p) d → Bool := fun
      | .sel cIdx k => selBit cIdx.val k.val
      | .conn u v => connBit u.clauseIdx.val u.copyIdx.val u.pos.val
          v.clauseIdx.val v.copyIdx.val v.pos.val
    have hcert : IsDagUnifCert p d connBit rBit oBit := by
      refine ⟨hRreflB, ?_, ?_, ?_, ?_, hOirreflB, ?_, ?_, ?_⟩
      · intro a ha b hb h
        rcases hRsymmB a ha b hb with h0 | h1
        · change rBit a b = false at h0; rw [h] at h0; cases h0
        · exact h1
      · intro a ha b hb z hz h1 h2
        rcases hRtransB a ha b hb z hz with h0 | h3
        · change (rBit a b && rBit b z) = false at h0; rw [h1, h2] at h0; cases h0
        · exact h3
      · intro cIdx hc k hk i₁ hi₁ i₂ hi₂ hf₁ hf₂ hsym
        have hg1 : p.1.getD i₁ (false, 0, []) = p.1[i₁] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁]
        have hg2 : p.1.getD i₂ (false, 0, []) = p.1[i₂] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]
        have h := hVarEqB cIdx hc k hk i₁ hi₁ i₂ hi₂
        rw [hg1, hg2] at h
        rcases h with h0 | h1
        · simp [hf₁, hf₂, hsym] at h0
        · exact h1
      · intro c₁ hc₁ k₁ hk₁ i₁ hi₁ c₂ hc₂ k₂ hk₂ i₂ hi₂ hR hf₁ hf₂
        have hg1 : p.1.getD i₁ (false, 0, []) = p.1[i₁] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁]
        have hg2 : p.1.getD i₂ (false, 0, []) = p.1[i₂] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]
        have h := hDecompB c₁ hc₁ k₁ hk₁ i₁ hi₁ c₂ hc₂ k₂ hk₂ i₂ hi₂
        rw [hg1, hg2] at h
        rcases h with h0 | ⟨⟨hsym, hlen⟩, hargs⟩
        · change (rBit _ _ && p.1[i₁].1 && p.1[i₂].1) = false at h0
          rw [hR, hf₁, hf₂] at h0; cases h0
        · refine ⟨hsym, hlen, fun t ht₁ ht₂ ↦ ?_⟩
          have ht := hargs t ht₁
          have hgt1 : p.1[i₁].2.2.getD t 0 = p.1[i₁].2.2[t] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht₁]
          have hgt2 : p.1[i₂].2.2.getD t 0 = p.1[i₂].2.2[t] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht₂]
          rw [hgt1, hgt2] at ht
          exact ht
      · intro a ha b hb z hz h1 h2
        rcases hOtransB a ha b hb z hz with h0 | h3
        · change (oBit a b && oBit b z) = false at h0; rw [h1, h2] at h0; cases h0
        · exact h3
      · intro a ha c₂ hc₂ k₂ hk₂ i₂ hi₂ hR hf₂ j hj
        have hg2 : p.1.getD i₂ (false, 0, []) = p.1[i₂] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₂]
        have h := hChildB a ha c₂ hc₂ k₂ hk₂ i₂ hi₂
        rw [hg2] at h
        rcases h with h0 | h1
        · change (rBit _ _ && p.1[i₂].1) = false at h0; rw [hR, hf₂] at h0; cases h0
        · exact h1 j hj
      · intro c₁ hc₁ k₁ hk₁ pos₁ hp₁ c₂ hc₂ k₂ hk₂ pos₂ hp₂ hconn
        have hg1 : p.2.1.getD c₁ [] = p.2.1[c₁] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc₁]
        have hg2 : p.2.1.getD c₂ [] = p.2.1[c₂] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc₂]
        have h := hCompatB c₁ hc₁ k₁ hk₁ pos₁ (by rwa [hg1]) c₂ hc₂ k₂ hk₂ pos₂ (by rwa [hg2])
        rw [hg1, hg2] at h
        have hgl1 : p.2.1[c₁].getD pos₁ (false, 0, []) = p.2.1[c₁][pos₁] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₁]
        have hgl2 : p.2.1[c₂].getD pos₂ (false, 0, []) = p.2.1[c₂][pos₂] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp₂]
        rw [hgl1, hgl2] at h
        rcases h with h0 | ⟨⟨⟨hpos, hrel⟩, hlen⟩, hargs⟩
        · change connBit c₁ k₁ pos₁ c₂ k₂ pos₂ = false at h0; rw [hconn] at h0; cases h0
        · refine ⟨hpos, hrel, hlen, fun t ht₁ ht₂ ↦ ?_⟩
          have ht := hargs t ht₁
          have hgt1 : p.2.1[c₁][pos₁].2.2.getD t 0 = p.2.1[c₁][pos₁].2.2[t] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht₁]
          have hgt2 : p.2.1[c₂][pos₂].2.2.getD t 0 = p.2.1[c₂][pos₂].2.2[t] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht₂]
          rw [hgt1, hgt2] at ht
          exact ht
    have hunif := (dagUnif_iff_unifiable hwf d connBit).mp ⟨rBit, oBit, hcert⟩
    refine ⟨hwf, val, ⟨?_, ?_, ?_, hunif, ?_⟩⟩
    · obtain ⟨cIdx, hcIdx, hst, hsel⟩ := hstartB
      exact ⟨⟨cIdx, by omega⟩, hdPos, by simpa [ofFlat_isStart] using hst, hsel⟩
    · intro c₁ k₁ pos₁ hsel₁
      have hc₁ : c₁.val < c := by have := c₁.isLt; omega
      have hp₁ : pos₁.val < p.2.1[c₁.val].length :=
        lt_of_lt_of_eq pos₁.isLt (ofFlat_clause_length p c₁)
      have h := hconnB c₁.val hc₁ k₁.val k₁.isLt
      rcases h with h0 | h1
      · change selBit c₁.val k₁.val = false at h0
        change selBit c₁.val k₁.val = true at hsel₁
        rw [hsel₁] at h0; cases h0
      · have hg1 : p.2.1.getD c₁.val [] = p.2.1[c₁.val] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc₁]
        obtain ⟨c₂, hc₂, k₂, hk₂, ⟨hne, hsel₂⟩, pos₂, hp₂, hconn⟩ :=
          h1 pos₁.val (by rwa [hg1])
        have hg2 : p.2.1.getD c₂ [] = p.2.1[c₂] := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc₂]
        rw [hg2] at hp₂
        refine ⟨⟨c₂, by omega⟩, ⟨k₂, hk₂⟩,
          ⟨pos₂, by rw [ofFlat_clause_length p ⟨c₂, by omega⟩]; exact hp₂⟩, ?_, hsel₂, hconn⟩
        intro heq
        rcases Prod.mk.inj heq with ⟨hcEq, hkEq⟩
        have hcVal : c₂ = c₁.val := congrArg Fin.val hcEq
        have hkVal : k₂ = k₁.val := hkEq
        simp [hcVal, hkVal] at hne
    · have hcardEq : (selectedMatrix val).card =
          (List.range nSel).countP fun idx ↦ w₁.getD idx false := by
        rw [List.countP_eq_length_filter]
        have hnodup : ((List.range nSel).filter fun idx ↦ w₁.getD idx false).Nodup :=
          List.Nodup.filter _ List.nodup_range
        rw [← List.toFinset_card_of_nodup hnodup]
        refine Finset.card_bij (fun inst _ ↦ inst.1.val * d + inst.2) ?_ ?_ ?_
        · intro inst hinst
          obtain ⟨hk, hsel⟩ := mem_selectedMatrix_iff.mp hinst
          have hc : inst.1.val < c := by have := inst.1.isLt; omega
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range]
          refine ⟨?_, hsel⟩
          calc _ < inst.1.val * d + d := Nat.add_lt_add_left hk _
            _ = (inst.1.val + 1) * d := by rw [Nat.succ_mul]
            _ ≤ c * d := Nat.mul_le_mul_right d hc
        · intro a ha b hb hab
          obtain ⟨hka, _⟩ := mem_selectedMatrix_iff.mp ha
          obtain ⟨hkb, _⟩ := mem_selectedMatrix_iff.mp hb
          have hda : (a.1.val * d + a.2) / d = a.1.val := by
            rw [Nat.mul_comm a.1.val d, Nat.mul_add_div hdPos, Nat.div_eq_of_lt hka, Nat.add_zero]
          have hdb : (b.1.val * d + b.2) / d = b.1.val := by
            rw [Nat.mul_comm b.1.val d, Nat.mul_add_div hdPos, Nat.div_eq_of_lt hkb, Nat.add_zero]
          have hma : (a.1.val * d + a.2) % d = a.2 := by
            rw [Nat.mul_comm a.1.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt hka]
          have hmb : (b.1.val * d + b.2) % d = b.2 := by
            rw [Nat.mul_comm b.1.val d, Nat.mul_add_mod, Nat.mod_eq_of_lt hkb]
          ext
          · rw [← hda, ← hdb, hab]
          · rw [← hma, ← hmb, hab]
        · intro idx hidx
          simp only [List.mem_toFinset, List.mem_filter, List.mem_range] at hidx
          have hcd : idx / d < c := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx.1)
          have hmod' : idx % d < d := Nat.mod_lt _ hdPos
          have hre : idx / d * d + idx % d = idx := by
            rw [Nat.mul_comm]; exact Nat.div_add_mod idx d
          refine ⟨(⟨idx / d, by omega⟩, idx % d), ?_, hre⟩
          rw [mem_selectedMatrix_iff]
          exact ⟨hmod', by simpa [val, selBit, hre] using hidx.2⟩
      rw [hcardEq]
      exact hdepthB
    · intro path
      let bitW2 (idx : ℕ) : Bool :=
        if idx < strideOcc then
          if 0 < l then
            let slot := idx / l
            let pos := idx % l
            let cIdx := slot / d
            let k := slot % d
            if hc : cIdx < c then
              if hmem : (⟨cIdx, by omega⟩, k) ∈ selectedMatrix val then
                decide ((path (⟨cIdx, by omega⟩, k) hmem).val = pos)
              else false
            else false
          else false
        else false
      let w₂ : List Bool := (List.range L2).map bitW2
      have hw₂len : w₂.length = L2 := by simp [w₂]
      have hw₂_getD : ∀ cIdx (hc : cIdx < c) k (hk : k < d) pos (hp : pos < p.2.1[cIdx].length)
          (hmem : (⟨cIdx, by omega⟩, k) ∈ selectedMatrix val),
          w₂.getD ((cIdx * d + k) * l + pos) false =
            decide ((path (⟨cIdx, by omega⟩, k) hmem).val = pos) := by
        intro cIdx hc k hk pos hp hmem
        have hlpos : pos < l := lt_of_lt_of_le hp (length_le_flatten hc)
        have hltOcc : (cIdx * d + k) * l + pos < strideOcc := flatNodeIndex_lt hc hk hlpos
        have hlgt : 0 < l := Nat.lt_of_le_of_lt (Nat.zero_le _) hlpos
        have hdiv : ((cIdx * d + k) * l + pos) / l = cIdx * d + k := by
          rw [Nat.mul_comm _ l, Nat.mul_add_div hlgt, Nat.div_eq_of_lt hlpos, Nat.add_zero]
        have hmod' : ((cIdx * d + k) * l + pos) % l = pos := by
          rw [Nat.mul_comm _ l, Nat.mul_add_mod, Nat.mod_eq_of_lt hlpos]
        have hc_d : (cIdx * d + k) / d = cIdx := by
          rw [Nat.mul_comm cIdx d, Nat.mul_add_div hdPos, Nat.div_eq_of_lt hk, Nat.add_zero]
        have hk_m : (cIdx * d + k) % d = k := by
          rw [Nat.mul_comm cIdx d, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
        simp only [w₂, List.getD_eq_getElem?_getD, List.getElem?_map,
          List.getElem?_range (lt_of_lt_of_le hltOcc hL2), Option.map_some, Option.getD_some,
          bitW2, hltOcc, ↓reduceIte, hlgt, hdiv, hmod', hc_d, hk_m, hc, ↓reduceDIte, hmem]
        have hPathEq : ∀ (a b : (ofFlat p).ClauseInst) (ha : a ∈ selectedMatrix val)
            (hb : b ∈ selectedMatrix val), a = b → (path a ha).val = (path b hb).val := by
          rintro a _ ha hb rfl; rfl
        rw [hPathEq _ _ _ hmem (by ext <;> simp [hdiv, hc_d, hk_m])]
      have hvp : isValidPathBits (p, d) w₁ w₂ = true := by
        rw [isValidPathBits_eq_true_iff]
        dsimp only
        intro cIdx hc k hk
        cases hsel : w₁.getD (cIdx * d + k) false with
        | false => exact Or.inl rfl
        | true =>
          refine Or.inr ?_
          have hmem : (⟨cIdx, by omega⟩, k) ∈ selectedMatrix val :=
            mem_selectedMatrix_iff.mpr ⟨hk, hsel⟩
          have hg : p.2.1.getD cIdx [] = p.2.1[cIdx] := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc]
          rw [hg]
          have hposLt : (path (⟨cIdx, by omega⟩, k) hmem).val < p.2.1[cIdx].length :=
            lt_of_lt_of_eq (path (⟨cIdx, by omega⟩, k) hmem).isLt
              (ofFlat_clause_length p ⟨cIdx, by omega⟩)
          have hcongr : (List.range p.2.1[cIdx].length).countP
              (fun pos ↦ w₂.getD ((cIdx * d + k) * l + pos) false) =
              (List.range p.2.1[cIdx].length).countP
              (fun pos ↦ decide ((path (⟨cIdx, by omega⟩, k) hmem).val = pos)) := by
            rw [List.countP_eq_length_filter, List.countP_eq_length_filter]
            congr 1
            apply List.filter_congr
            intro pos hpos
            exact hw₂_getD cIdx hc k hk pos (List.mem_range.mp hpos) hmem
          rw [hcongr, List.countP_eq_length_filter]
          have hfilt : (List.range p.2.1[cIdx].length).filter
              (fun pos ↦ decide ((path (⟨cIdx, by omega⟩, k) hmem).val = pos)) =
              [(path (⟨cIdx, by omega⟩, k) hmem).val] := by
            have hnodup := List.Nodup.filter
              (fun pos ↦ decide ((path (⟨cIdx, by omega⟩, k) hmem).val = pos))
              (List.nodup_range (n := p.2.1[cIdx].length))
            have hmemEq : ∀ x, x ∈ (List.range p.2.1[cIdx].length).filter
                (fun pos ↦ decide ((path (⟨cIdx, by omega⟩, k) hmem).val = pos)) ↔
                x = (path (⟨cIdx, by omega⟩, k) hmem).val := by
              intro x
              simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
              exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ hposLt, h.symm⟩⟩
            cases hlist : (List.range p.2.1[cIdx].length).filter
                (fun pos ↦ decide ((path (⟨cIdx, by omega⟩, k) hmem).val = pos)) with
            | nil =>
              have := (hmemEq _).mpr rfl
              simp [hlist] at this
            | cons a rest =>
              have ha : a = (path (⟨cIdx, by omega⟩, k) hmem).val :=
                (hmemEq a).mp (by simp [hlist])
              subst ha
              cases rest with
              | nil => rfl
              | cons b bs =>
                have hb : b = (path (⟨cIdx, by omega⟩, k) hmem).val :=
                  (hmemEq b).mp (by simp [hlist])
                rw [hlist] at hnodup
                simp [hb] at hnodup
          simp [hfilt]
      have hclosed := hall w₂ hw₂len
      rw [htake_drop w₁ w₂ hw₁len, Bool.and_eq_true, Bool.or_eq_true, hvp] at hclosed
      have hclTrue : isClosedPathBits (p, d) w₁ w₂ = true := by
        simpa using hclosed.2
      rw [isClosedPathBits_eq_true_iff] at hclTrue
      dsimp only at hclTrue
      obtain ⟨c₁, hc₁, k₁, hk₁, hsel₁, pos₁, hp₁, hw2₁,
        c₂, hc₂, k₂, hk₂, ⟨hne, hsel₂⟩, pos₂, hp₂, hw2₂, hconn⟩ := hclTrue
      have hg1 : p.2.1.getD c₁ [] = p.2.1[c₁] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc₁]
      have hg2 : p.2.1.getD c₂ [] = p.2.1[c₂] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc₂]
      rw [hg1] at hp₁; rw [hg2] at hp₂
      have hmem₁ : (⟨c₁, by omega⟩, k₁) ∈ selectedMatrix val :=
        mem_selectedMatrix_iff.mpr ⟨hk₁, hsel₁⟩
      have hmem₂ : (⟨c₂, by omega⟩, k₂) ∈ selectedMatrix val :=
        mem_selectedMatrix_iff.mpr ⟨hk₂, hsel₂⟩
      rw [hw₂_getD c₁ hc₁ k₁ hk₁ pos₁ hp₁ hmem₁, decide_eq_true_eq] at hw2₁
      rw [hw₂_getD c₂ hc₂ k₂ hk₂ pos₂ hp₂ hmem₂, decide_eq_true_eq] at hw2₂
      have hneInst : ((⟨c₁, by omega⟩, k₁) : (ofFlat p).ClauseInst) ≠ (⟨c₂, by omega⟩, k₂) := by
        intro heq
        rcases Prod.mk.inj heq with ⟨hcEq, hkEq⟩
        have hcVal : c₁ = c₂ := congrArg Fin.val hcEq
        simp [hcVal, hkEq] at hne
      rw [FOProblem.isClosedPath_iff]
      refine ⟨(⟨c₁, by omega⟩, k₁), hmem₁, (⟨c₂, by omega⟩, k₂), hmem₂, hneInst,
        (FOProblem.connected_iff _ _ _ _).mpr ?_⟩
      let u : BoundedLitOcc (ofFlat p) d := ⟨⟨c₁, by omega⟩, ⟨k₁, hk₁⟩, path _ hmem₁⟩
      let v : BoundedLitOcc (ofFlat p) d := ⟨⟨c₂, by omega⟩, ⟨k₂, hk₂⟩, path _ hmem₂⟩
      have huEq : u.toLitOcc = ⟨(⟨c₁, by omega⟩, k₁), path _ hmem₁⟩ := BoundedLitOcc.toLitOcc_eq u
      have hvEq : v.toLitOcc = ⟨(⟨c₂, by omega⟩, k₂), path _ hmem₂⟩ := BoundedLitOcc.toLitOcc_eq v
      rcases hconn with h12 | h21
      · refine Or.inl ?_
        rw [← huEq, ← hvEq]
        refine mem_selectedConns_of_true (u := u) (v := v) ?_
          (by rw [BoundedLitOcc.inst_eq, BoundedLitOcc.inst_eq]; exact hneInst) hsel₁ hsel₂
        dsimp only [val, connBit, u, v]
        rw [hw2₁, hw2₂]
        exact h12
      · refine Or.inr ?_
        rw [← huEq, ← hvEq]
        refine mem_selectedConns_of_true (u := v) (v := u) ?_
          (by rw [BoundedLitOcc.inst_eq, BoundedLitOcc.inst_eq]; exact hneInst.symm) hsel₂ hsel₁
        dsimp only [val, connBit, u, v]
        rw [hw2₁, hw2₂]
        exact h21

/-- **Theorem (Complexity Bound)** (`thm:complexity`, Section 4.4, `main.tex:423-435`):
Solving the matrix SAT encoding $\mathcal{E}_M$ is in the complexity class $\Sigma_2^P$
(`Cslib.Complexity.SigmaP 2`) with respect to both the size of the input problem and the size of
the matrix proof (`d` encoded in unary). -/
theorem matrixEncodingLanguage_mem_SigmaP_two :
    MatrixEncodingLanguage ∈ Cslib.Complexity.SigmaP 2 encMatrixInstance := by
  rw [Cslib.Complexity.mem_SigmaP]
  exact ⟨[sigma2Poly1, sigma2Poly2], matrixSigma2Verifier, rfl,
    computableInPolyTime_matrixSigma2Verifier, isAlternatingVerifier_matrixSigma2⟩

end Papers.arxiv_2402_10610
