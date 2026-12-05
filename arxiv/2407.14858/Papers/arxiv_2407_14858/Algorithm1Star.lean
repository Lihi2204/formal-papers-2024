module

public import Papers.arxiv_2407_14858.QuasigroupBasics

/-!
# Generalized Cipher Algorithm 1* and Specialization to the Markovski Algorithm

Formalizes Algorithm 1* (encryption and decryption over even-length plaintexts using iterated
quasigroup translations with ciphertext-feedback leaders and iterated orthogonal-pair maps)
and its specialization to the classical Markovski cipher from Section 2 of Malyutina, Popov,
and Shcherbacov (`arXiv:2407.14858v1`).

## Main declarations

- `Algorithm1StarParams`: key/parameter specification for $n$ rounds (`2 * n` plaintext symbols):
  `2 * n` quasigroup structures, `2 * n` translation kinds (`left`, `right`, `middle`), `n`
  orthogonal-pair permutations on `Q × Q`, two initial leader elements `(leader1, leader2)`, and
  `3 * n` integer exponents `exp1, exp2, exp3 : Fin n → ℤ`.
- `Algorithm1StarParams.stepEncrypt`, `Algorithm1StarParams.stepDecrypt`: single-round
  encryption and decryption maps on `Q × Q` parameterized by round index `i : Fin n` and
  current leaders.
- `Algorithm1StarParams.encrypt`, `Algorithm1StarParams.decrypt`: full $n$-round encryption and
  decryption on `Fin (2 * n) → Q`, chaining each round's ciphertext pair `(v'_{2i}, v'_{2i+1})`
  as the leaders of round `i + 1`.
- `Algorithm1StarParams.decrypt_encrypt`, `Algorithm1StarParams.encrypt_decrypt`,
  `Algorithm1StarParams.toPerm`: exact round-trip invertibility of Algorithm 1* for arbitrary
  quasigroups, leaders, and exponents.
- `Algorithm1StarParams.markovskiParams`, `Algorithm1StarParams.markovskiEncrypt`,
  `Algorithm1StarParams.markovskiDecrypt`, `Algorithm1StarParams.markovskiDecrypt_encrypt`:
  specialization of Algorithm 1* to the classical Markovski cipher (single quasigroup, left
  translations, unit exponents, and identity orthogonal-pair maps).

## Source correspondence

`main.tex` (`arXiv:2407.14858v1`):
- Algorithm 1* (`main.tex:252-301`): `Algorithm1StarParams`, `Algorithm1StarParams.stepEncrypt`,
  `Algorithm1StarParams.stepDecrypt`, `Algorithm1StarParams.encrypt`,
  `Algorithm1StarParams.decrypt`, `Algorithm1StarParams.decrypt_encrypt`,
  `Algorithm1StarParams.encrypt_decrypt`, `Algorithm1StarParams.toPerm`.
- Markovski specialization (`main.tex:302-309`): `Algorithm1StarParams.markovskiParams`,
  `Algorithm1StarParams.markovskiEncrypt`, `Algorithm1StarParams.markovskiDecrypt`,
  `Algorithm1StarParams.markovskiDecrypt_encrypt`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2407_14858

/-! ### Key Parameters and Single-Round Operations of Algorithm 1* -/

/-- Key and operation specification for `n` rounds of **Algorithm 1*** over carrier `Q`
(encrypting plaintexts of even length `2 * n`). -/
structure Algorithm1StarParams (Q : Type*) (n : ℕ) where
  /-- Binary quasigroup operations `g₁, ..., g_{2n}` used for the `2n` symbol translations. -/
  qOp : Fin (2 * n) → Quasigroup Q
  /-- Translation kind (left, right, or middle) for each of the `2n` quasigroups. -/
  tKind : Fin (2 * n) → TranslationKind
  /-- Orthogonal-pair permutations `F₁, ..., Fₙ` acting on pairs in `Q × Q`. -/
  roundPerm : Fin n → Equiv.Perm (Q × Q)
  /-- First initial leader element `l₁ : Q` used in Step 1. -/
  leader1 : Q
  /-- Second initial leader element `l₂ : Q` used in Step 1. -/
  leader2 : Q
  /-- Exponents `a_{i,1} : ℤ` applied to the odd-indexed translation in round `i`. -/
  exp1 : Fin n → ℤ
  /-- Exponents `a_{i,2} : ℤ` applied to the even-indexed translation in round `i`. -/
  exp2 : Fin n → ℤ
  /-- Exponents `a_{i,3} : ℤ` applied to the orthogonal-pair permutation `Fᵢ` in round `i`. -/
  exp3 : Fin n → ℤ

namespace Algorithm1StarParams

/-- Even-position index `2 * i` in `Fin (2 * n)`. -/
def evenIdx {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨2 * i.val, by omega⟩

/-- Odd-position index `2 * i + 1` in `Fin (2 * n)`. -/
def oddIdx {n : ℕ} (i : Fin n) : Fin (2 * n) :=
  ⟨2 * i.val + 1, by omega⟩

section Operations

variable {Q : Type*} {n : ℕ} (params : Algorithm1StarParams Q n)

/-- Single round `i` of **Algorithm 1* encryption** with current leaders `(l₁, l₂)`:
computes `v₁ = ({}_{g_{2i}} T_{l₁})^{a_{i,1}}(u₁)`, `v₂ = ({}_{g_{2i+1}} T_{l₂})^{a_{i,2}}(u₂)`,
and returns `Fᵢ^{a_{i,3}}(v₁, v₂)`. -/
def stepEncrypt (i : Fin n) (leaders : Q × Q) (u : Q × Q) : Q × Q :=
  let t1 := @translationPerm Q (params.qOp (evenIdx i)) (params.tKind (evenIdx i)) leaders.1
  let t2 := @translationPerm Q (params.qOp (oddIdx i)) (params.tKind (oddIdx i)) leaders.2
  let v1 := (t1 ^ params.exp1 i) u.1
  let v2 := (t2 ^ params.exp2 i) u.2
  (params.roundPerm i ^ params.exp3 i) (v1, v2)

/-- Definitional unfolding of `stepEncrypt`. -/
theorem stepEncrypt_def (i : Fin n) (leaders : Q × Q) (u : Q × Q) :
    params.stepEncrypt i leaders u =
      (params.roundPerm i ^ params.exp3 i)
        (((@translationPerm Q (params.qOp ⟨2 * i.val, by omega⟩)
              (params.tKind ⟨2 * i.val, by omega⟩) leaders.1) ^ params.exp1 i) u.1,
          ((@translationPerm Q (params.qOp ⟨2 * i.val + 1, by omega⟩)
              (params.tKind ⟨2 * i.val + 1, by omega⟩) leaders.2) ^ params.exp2 i) u.2) :=
  rfl

/-- Single round `i` of **Algorithm 1* decryption** with current leaders `(l₁, l₂)`:
computes `(v₁, v₂) = Fᵢ^{-a_{i,3}}(v'₁, v'₂)` and returns
`(({}_{g_{2i}} T_{l₁})^{-a_{i,1}}(v₁), ({}_{g_{2i+1}} T_{l₂})^{-a_{i,2}}(v₂))`. -/
def stepDecrypt (i : Fin n) (leaders : Q × Q) (v' : Q × Q) : Q × Q :=
  let v := (params.roundPerm i ^ (-params.exp3 i)) v'
  let t1 := @translationPerm Q (params.qOp (evenIdx i)) (params.tKind (evenIdx i)) leaders.1
  let t2 := @translationPerm Q (params.qOp (oddIdx i)) (params.tKind (oddIdx i)) leaders.2
  ((t1 ^ (-params.exp1 i)) v.1, (t2 ^ (-params.exp2 i)) v.2)

/-- Definitional unfolding of `stepDecrypt`. -/
theorem stepDecrypt_def (i : Fin n) (leaders : Q × Q) (v' : Q × Q) :
    params.stepDecrypt i leaders v' =
      (((@translationPerm Q (params.qOp ⟨2 * i.val, by omega⟩)
            (params.tKind ⟨2 * i.val, by omega⟩) leaders.1) ^ (-params.exp1 i))
          ((params.roundPerm i ^ (-params.exp3 i)) v').1,
        ((@translationPerm Q (params.qOp ⟨2 * i.val + 1, by omega⟩)
            (params.tKind ⟨2 * i.val + 1, by omega⟩) leaders.2) ^ (-params.exp2 i))
          ((params.roundPerm i ^ (-params.exp3 i)) v').2) :=
  rfl

/-- Round-level left invertibility: `stepDecrypt` inverts `stepEncrypt` for fixed leaders. -/
@[simp]
theorem stepDecrypt_stepEncrypt (i : Fin n) (leaders u : Q × Q) :
    params.stepDecrypt i leaders (params.stepEncrypt i leaders u) = u := by
  dsimp only [stepDecrypt, stepEncrypt]
  have hF :
      (params.roundPerm i ^ (-params.exp3 i))
        ((params.roundPerm i ^ params.exp3 i)
          (((@translationPerm Q (params.qOp (evenIdx i))
                (params.tKind (evenIdx i)) leaders.1) ^ params.exp1 i) u.1,
            ((@translationPerm Q (params.qOp (oddIdx i))
                (params.tKind (oddIdx i)) leaders.2) ^ params.exp2 i) u.2)) =
        (((@translationPerm Q (params.qOp (evenIdx i))
              (params.tKind (evenIdx i)) leaders.1) ^ params.exp1 i) u.1,
          ((@translationPerm Q (params.qOp (oddIdx i))
              (params.tKind (oddIdx i)) leaders.2) ^ params.exp2 i) u.2) := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq]
  rw [hF]
  ext
  · dsimp only
    rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq]
  · dsimp only
    rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq]

/-- Round-level right invertibility: `stepEncrypt` inverts `stepDecrypt` for fixed leaders. -/
@[simp]
theorem stepEncrypt_stepDecrypt (i : Fin n) (leaders v' : Q × Q) :
    params.stepEncrypt i leaders (params.stepDecrypt i leaders v') = v' := by
  dsimp only [stepEncrypt, stepDecrypt]
  have h1 :
      ((@translationPerm Q (params.qOp (evenIdx i))
            (params.tKind (evenIdx i)) leaders.1) ^ params.exp1 i)
          (((@translationPerm Q (params.qOp (evenIdx i))
                (params.tKind (evenIdx i)) leaders.1) ^ (-params.exp1 i))
            ((params.roundPerm i ^ (-params.exp3 i)) v').1) =
        ((params.roundPerm i ^ (-params.exp3 i)) v').1 := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq]
  have h2 :
      ((@translationPerm Q (params.qOp (oddIdx i))
            (params.tKind (oddIdx i)) leaders.2) ^ params.exp2 i)
          (((@translationPerm Q (params.qOp (oddIdx i))
                (params.tKind (oddIdx i)) leaders.2) ^ (-params.exp2 i))
            ((params.roundPerm i ^ (-params.exp3 i)) v').2) =
        ((params.roundPerm i ^ (-params.exp3 i)) v').2 := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq]
  rw [h1, h2, ← Prod.eta ((params.roundPerm i ^ (-params.exp3 i)) v'),
    ← Equiv.Perm.mul_apply, ← zpow_add, add_neg_cancel, zpow_zero, Equiv.Perm.coe_one, id_eq]

/-! ### Full $n$-Round Encryption and Decryption -/

/-- Recursive prefix encryption producing ciphertext pairs for rounds `0, ..., k - 1` (`k ≤ n`)
along with the leaders `(l₁, l₂)` ready for round `k`. -/
def encryptPrefix :
    (k : ℕ) → k ≤ n → (Fin (2 * n) → Q) → (Fin (2 * k) → Q) × (Q × Q)
  | 0, _, _ => (Fin.elim0, (params.leader1, params.leader2))
  | k + 1, hk, u =>
      let prev := encryptPrefix k (by omega) u
      let ik : Fin n := ⟨k, hk⟩
      let pair := params.stepEncrypt ik prev.2 (u (evenIdx ik), u (oddIdx ik))
      let out : Fin (2 * (k + 1)) → Q := fun j ↦
        if hj : j.val < 2 * k then
          prev.1 ⟨j.val, hj⟩
        else if j.val = 2 * k then
          pair.1
        else
          pair.2
      (out, pair)

/-- **Algorithm 1* encryption** (`main.tex:253-274`): encrypts a plaintext `u : Fin (2 * n) → Q`
across `n` rounds, feeding each round's ciphertext pair as the next round's leaders. -/
def encrypt (u : Fin (2 * n) → Q) : Fin (2 * n) → Q :=
  (params.encryptPrefix n (le_refl n) u).1

/-- Round leaders during **Algorithm 1* decryption** of ciphertext `v' : Fin (2 * n) → Q`:
`(leader1, leader2)` for round `0`, and `(v'_{2(i-1)}, v'_{2(i-1)+1})` for round `i > 0`. -/
def decryptLeaders (v' : Fin (2 * n) → Q) (i : Fin n) : Q × Q :=
  if hi : i.val = 0 then
    (params.leader1, params.leader2)
  else
    let prev : Fin n := ⟨i.val - 1, by omega⟩
    (v' (evenIdx prev), v' (oddIdx prev))

/-- **Algorithm 1* decryption** (`main.tex:279-300`): decrypts a ciphertext `v' : Fin (2 * n) → Q`
by inverting each round `i : Fin n` using `decryptLeaders v' i`. -/
def decrypt (v' : Fin (2 * n) → Q) : Fin (2 * n) → Q := fun j ↦
  let i : Fin n := ⟨j.val / 2, by omega⟩
  let dec := params.stepDecrypt i (params.decryptLeaders v' i) (v' (evenIdx i), v' (oddIdx i))
  if j.val % 2 = 0 then dec.1 else dec.2

private theorem encryptPrefix_even (k : ℕ) (hk : k ≤ n) (u : Fin (2 * n) → Q)
    (i : Fin n) (hi : i.val < k) :
    (params.encryptPrefix k hk u).1 ⟨2 * i.val, by omega⟩ =
      (params.stepEncrypt i (params.encryptPrefix i.val (by omega) u).2
        (u (evenIdx i), u (oddIdx i))).1 := by
  induction k with
  | zero => omega
  | succ k ih =>
      simp only [encryptPrefix]
      split_ifs with hlt h2k
      · exact ih (by omega) (by omega)
      · have heq : i = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
        subst heq
        rfl
      · omega

private theorem encryptPrefix_odd (k : ℕ) (hk : k ≤ n) (u : Fin (2 * n) → Q)
    (i : Fin n) (hi : i.val < k) :
    (params.encryptPrefix k hk u).1 ⟨2 * i.val + 1, by omega⟩ =
      (params.stepEncrypt i (params.encryptPrefix i.val (by omega) u).2
        (u (evenIdx i), u (oddIdx i))).2 := by
  induction k with
  | zero => omega
  | succ k ih =>
      simp only [encryptPrefix]
      split_ifs with hlt h2k
      · exact ih (by omega) (by omega)
      · omega
      · have heq : i = ⟨k, hk⟩ := Fin.ext (by dsimp only; omega)
        subst heq
        rfl

private theorem encryptPrefix_snd_eq_leaders (u : Fin (2 * n) → Q) (i : Fin n) :
    (params.encryptPrefix i.val (by omega) u).2 = params.decryptLeaders (params.encrypt u) i := by
  dsimp only [decryptLeaders, encrypt]
  split_ifs with hi
  · obtain ⟨iv, hiv⟩ := i
    simp only at hi
    subst hi
    rfl
  · let prev : Fin n := ⟨i.val - 1, by omega⟩
    have heven : (params.encryptPrefix n (le_refl n) u).1 (evenIdx prev) =
        (params.stepEncrypt prev (params.encryptPrefix prev.val (by omega) u).2
          (u (evenIdx prev), u (oddIdx prev))).1 :=
      params.encryptPrefix_even n (le_refl n) u prev prev.isLt
    have hodd : (params.encryptPrefix n (le_refl n) u).1 (oddIdx prev) =
        (params.stepEncrypt prev (params.encryptPrefix prev.val (by omega) u).2
          (u (evenIdx prev), u (oddIdx prev))).2 :=
      params.encryptPrefix_odd n (le_refl n) u prev prev.isLt
    rw [heven, hodd]
    obtain ⟨iv, hiv⟩ := i
    rcases iv with _ | m
    · exact absurd rfl hi
    · rfl

/-- **Main correctness theorem for Algorithm 1***: decrypting the encryption of any plaintext
`u : Fin (2 * n) → Q` recovers `u` identically. -/
@[simp]
theorem decrypt_encrypt (u : Fin (2 * n) → Q) :
    params.decrypt (params.encrypt u) = u := by
  ext j
  dsimp only [decrypt]
  let i : Fin n := ⟨j.val / 2, by omega⟩
  have heven : (params.encrypt u) (evenIdx i) =
      (params.stepEncrypt i (params.encryptPrefix i.val (by omega) u).2
        (u (evenIdx i), u (oddIdx i))).1 :=
    params.encryptPrefix_even n (le_refl n) u i i.isLt
  have hodd : (params.encrypt u) (oddIdx i) =
      (params.stepEncrypt i (params.encryptPrefix i.val (by omega) u).2
        (u (evenIdx i), u (oddIdx i))).2 :=
    params.encryptPrefix_odd n (le_refl n) u i i.isLt
  have hpair :
      ((params.encrypt u) (evenIdx i), (params.encrypt u) (oddIdx i)) =
        params.stepEncrypt i (params.encryptPrefix i.val (by omega) u).2
          (u (evenIdx i), u (oddIdx i)) :=
    Prod.ext heven hodd
  rw [← params.encryptPrefix_snd_eq_leaders u i, hpair, stepDecrypt_stepEncrypt]
  split_ifs with hmod
  · dsimp only
    congr 1
    exact Fin.ext (by dsimp [evenIdx, i]; omega)
  · dsimp only
    congr 1
    exact Fin.ext (by dsimp [oddIdx, i]; omega)

/-- **Right invertibility of Algorithm 1***: encrypting the decryption of any ciphertext
`v' : Fin (2 * n) → Q` recovers `v'` identically. -/
@[simp]
theorem encrypt_decrypt (v' : Fin (2 * n) → Q) :
    params.encrypt (params.decrypt v') = v' := by
  suffices h :
      ∀ (k : ℕ) (hk : k ≤ n),
        (∀ j : Fin (2 * k),
          (params.encryptPrefix k hk (params.decrypt v')).1 j = v' ⟨j.val, by omega⟩) ∧
        (params.encryptPrefix k hk (params.decrypt v')).2 =
          if hk0 : k = 0 then (params.leader1, params.leader2)
          else (v' (evenIdx ⟨k - 1, by omega⟩), v' (oddIdx ⟨k - 1, by omega⟩)) by
    ext j
    exact (h n (le_refl n)).1 j
  intro k hk
  induction k with
  | zero =>
      refine ⟨fun j ↦ Fin.elim0 j, ?_⟩
      rfl
  | succ k ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      let ik : Fin n := ⟨k, hk⟩
      have hlead :
          (params.encryptPrefix k (by omega) (params.decrypt v')).2 =
            params.decryptLeaders v' ik := by
        rw [ih2]
        rfl
      have hdec_even :
          params.decrypt v' (evenIdx ik) =
            (params.stepDecrypt ik (params.decryptLeaders v' ik)
              (v' (evenIdx ik), v' (oddIdx ik))).1 := by
        dsimp only [decrypt]
        have hi_eq : (⟨(evenIdx ik).val / 2, by omega⟩ : Fin n) = ik :=
          Fin.ext (by dsimp [evenIdx, ik]; omega)
        split_ifs with hmod
        · rw [hi_eq]
        · exfalso
          dsimp [evenIdx, ik] at hmod
          omega
      have hdec_odd :
          params.decrypt v' (oddIdx ik) =
            (params.stepDecrypt ik (params.decryptLeaders v' ik)
              (v' (evenIdx ik), v' (oddIdx ik))).2 := by
        dsimp only [decrypt]
        have hi_eq : (⟨(oddIdx ik).val / 2, by omega⟩ : Fin n) = ik :=
          Fin.ext (by dsimp [oddIdx, ik]; omega)
        split_ifs with hmod
        · exfalso
          dsimp [oddIdx, ik] at hmod
          omega
        · rw [hi_eq]
      have hstep :
          params.stepEncrypt ik (params.encryptPrefix k (by omega) (params.decrypt v')).2
              (params.decrypt v' (evenIdx ik), params.decrypt v' (oddIdx ik)) =
            (v' (evenIdx ik), v' (oddIdx ik)) := by
        rw [hlead, hdec_even, hdec_odd, stepEncrypt_stepDecrypt]
      refine ⟨fun j ↦ ?_, ?_⟩
      · dsimp only [encryptPrefix]
        split_ifs with hj hj2
        · exact ih1 ⟨j.val, hj⟩
        · rw [congrArg Prod.fst hstep]
          dsimp only
          congr 1
          exact Fin.ext (by dsimp [evenIdx, ik]; omega)
        · rw [congrArg Prod.snd hstep]
          dsimp only
          congr 1
          exact Fin.ext (by dsimp [oddIdx, ik]; omega)
      · dsimp only [encryptPrefix]
        rw [hstep]
        rfl

/-- **Algorithm 1*** packaged as an explicit permutation `Equiv.Perm (Fin (2 * n) → Q)`. -/
def toPerm : Equiv.Perm (Fin (2 * n) → Q) where
  toFun := params.encrypt
  invFun := params.decrypt
  left_inv := params.decrypt_encrypt
  right_inv := params.encrypt_decrypt

@[simp]
theorem toPerm_apply (u : Fin (2 * n) → Q) :
    params.toPerm u = params.encrypt u :=
  rfl

@[simp]
theorem toPerm_symm_apply (v' : Fin (2 * n) → Q) :
    params.toPerm.symm v' = params.decrypt v' :=
  rfl

end Operations

/-! ### Specialization to the Classical Markovski Algorithm -/

/-- Parameters realizing the **classical Markovski algorithm** (`main.tex:302-305`) as a
special case of Algorithm 1*: a single binary quasigroup `g`, left translations at every
position, unit exponents `1` on translations, and trivial orthogonal-pair permutations (`1`). -/
def markovskiParams {Q : Type*} (g : Quasigroup Q) (n : ℕ) (l₁ l₂ : Q) :
    Algorithm1StarParams Q n where
  qOp _ := g
  tKind _ := .left
  roundPerm _ := 1
  leader1 := l₁
  leader2 := l₂
  exp1 _ := 1
  exp2 _ := 1
  exp3 _ := 0

/-- Classical Markovski encryption as the specialization `markovskiParams g n l₁ l₂`. -/
def markovskiEncrypt {Q : Type*} (g : Quasigroup Q) (n : ℕ) (l₁ l₂ : Q)
    (u : Fin (2 * n) → Q) :
    Fin (2 * n) → Q :=
  (markovskiParams g n l₁ l₂).encrypt u

/-- Classical Markovski decryption as the specialization `markovskiParams g n l₁ l₂`. -/
def markovskiDecrypt {Q : Type*} (g : Quasigroup Q) (n : ℕ) (l₁ l₂ : Q)
    (v' : Fin (2 * n) → Q) :
    Fin (2 * n) → Q :=
  (markovskiParams g n l₁ l₂).decrypt v'

/-- Round-trip invertibility of the classical Markovski specialization. -/
theorem markovskiDecrypt_encrypt {Q : Type*} (g : Quasigroup Q) (n : ℕ) (l₁ l₂ : Q)
    (u : Fin (2 * n) → Q) :
    markovskiDecrypt g n l₁ l₂ (markovskiEncrypt g n l₁ l₂ u) = u :=
  (markovskiParams g n l₁ l₂).decrypt_encrypt u

end Algorithm1StarParams

end Papers.arxiv_2407_14858
