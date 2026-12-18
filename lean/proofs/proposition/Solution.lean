import Mathlib
import Target

open EggeFishburnEquation41

theorem mem_perm_range' {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n)) (x : ℕ) :
    x ∈ p ↔ 1 ≤ x ∧ x ≤ n := by
  rw [hp.mem_iff, List.mem_range'_1]; omega

theorem len_perm_range' {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n)) : p.length = n := by
  simpa using hp.length_eq

theorem getD_mem {p : List ℕ} {i : ℕ} (hi : i < p.length) : p.getD i 0 ∈ p := by
  rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi

theorem getD_inj {p : List ℕ} (hnd : p.Nodup) {i j : ℕ} (hi : i < p.length) (hj : j < p.length)
    (h : p.getD i 0 = p.getD j 0) : i = j := by
  rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj] at h
  exact hnd.getElem_inj_iff.mp h


theorem idx_of_sublist {m l : List ℕ} (h : m.Sublist l) :
    ∃ f : ℕ → ℕ, StrictMono f ∧ ∀ t, t < m.length → f t < l.length ∧ l.getD (f t) 0 = m.getD t 0 := by
  obtain ⟨f, hf⟩ := List.sublist_iff_exists_orderEmbedding_getElem?_eq.mp h
  refine ⟨f, f.strictMono, fun t ht => ?_⟩
  have h1 := hf t
  rw [List.getElem?_eq_getElem ht] at h1
  have hfl : f t < l.length := by
    by_contra hc; rw [List.getElem?_eq_none (by omega)] at h1; simp at h1
  refine ⟨hfl, ?_⟩
  rw [List.getD_eq_getElem _ _ hfl, List.getD_eq_getElem _ _ ht]
  rw [List.getElem?_eq_getElem hfl] at h1
  exact (Option.some_inj.mp h1).symm

theorem sublist3_idx {x y z : ℕ} {l : List ℕ} (h : [x, y, z].Sublist l) :
    ∃ i j k, i < j ∧ j < k ∧ k < l.length ∧ l.getD i 0 = x ∧ l.getD j 0 = y ∧ l.getD k 0 = z := by
  obtain ⟨f, hf, hget⟩ := idx_of_sublist h
  have h0 := hget 0 (by simp); have h1 := hget 1 (by simp); have h2 := hget 2 (by simp)
  simp at h0 h1 h2
  exact ⟨f 0, f 1, f 2, hf (by omega), hf (by omega), h2.1, h0.2, h1.2, h2.2⟩

theorem sublist4_idx {w x y z : ℕ} {l : List ℕ} (h : [w, x, y, z].Sublist l) :
    ∃ i j k t, i < j ∧ j < k ∧ k < t ∧ t < l.length ∧
      l.getD i 0 = w ∧ l.getD j 0 = x ∧ l.getD k 0 = y ∧ l.getD t 0 = z := by
  obtain ⟨f, hf, hget⟩ := idx_of_sublist h
  have h0 := hget 0 (by simp); have h1 := hget 1 (by simp); have h2 := hget 2 (by simp)
  have h3 := hget 3 (by simp)
  simp at h0 h1 h2 h3
  exact ⟨f 0, f 1, f 2, f 3, hf (by omega), hf (by omega), hf (by omega), h3.1, h0.2, h1.2, h2.2, h3.2⟩


theorem idx3_sublist {l : List ℕ} {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < l.length) :
    [l.getD i 0, l.getD j 0, l.getD k 0].Sublist l := by
  have hi : i < l.length := by omega
  have hj : j < l.length := by omega
  have s3 : [l.getD k 0].Sublist (l.drop (j + 1)) := by
    have e : (l.drop (j + 1)).drop (k - (j + 1)) = l.drop k := by rw [List.drop_drop]; congr 1; omega
    have h1 : List.Sublist ([l.getD k 0]) ((l.drop k)) := by
      rw [List.drop_eq_getElem_cons hk]; rw [List.singleton_sublist, List.mem_iff_getElem]; exact ⟨0, by simpa using hk, by simp [List.getElem?_eq_getElem hk]⟩
    have h2 : List.Sublist (l.drop k) (l.drop (j + 1)) := e ▸ List.drop_sublist _ _
    exact h1.trans h2
  have s2 : [l.getD j 0, l.getD k 0].Sublist (l.drop (i + 1)) := by
    have e : (l.drop (i + 1)).drop (j - (i + 1)) = l.drop j := by rw [List.drop_drop]; congr 1; omega
    have h2 : List.Sublist (l.drop j) (l.drop (i + 1)) := e ▸ List.drop_sublist _ _
    refine List.Sublist.trans ?_ h2
    rw [List.drop_eq_getElem_cons hj, List.getD_eq_getElem _ _ hj]
    exact List.Sublist.cons_cons _ s3
  have h0 : List.Sublist (l.drop i) (l) := List.drop_sublist _ _
  refine List.Sublist.trans ?_ h0
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem _ _ hi]
  exact List.Sublist.cons_cons _ s2

theorem idx4_sublist {l : List ℕ} {i j k t : ℕ} (hij : i < j) (hjk : j < k) (hkt : k < t)
    (ht : t < l.length) :
    [l.getD i 0, l.getD j 0, l.getD k 0, l.getD t 0].Sublist l := by
  have hi : i < l.length := by omega
  have s3 : [l.getD j 0, l.getD k 0, l.getD t 0].Sublist (l.drop (i + 1)) := by
    have e : (l.drop (i + 1)).drop (j - (i + 1)) = l.drop j := by rw [List.drop_drop]; congr 1; omega
    have h2 : List.Sublist (l.drop j) (l.drop (i + 1)) := e ▸ List.drop_sublist _ _
    refine List.Sublist.trans ?_ h2
    have h := idx3_sublist (l := l.drop j) (i := 0) (j := k - j) (k := t - j) (by omega) (by omega)
      (by simp; omega)
    have g0 : (l.drop j).getD 0 0 = l.getD j 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_drop]
    have g1 : (l.drop j).getD (k - j) 0 = l.getD k 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop, show j + (k - j) = k by omega]
    have g2 : (l.drop j).getD (t - j) 0 = l.getD t 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_drop, show j + (t - j) = t by omega]
    rwa [g0, g1, g2] at h
  have h0 : List.Sublist (l.drop i) (l) := List.drop_sublist _ _
  refine List.Sublist.trans ?_ h0
  rw [List.drop_eq_getElem_cons hi, List.getD_eq_getElem _ _ hi]
  exact List.Sublist.cons_cons _ s3

theorem occ321 {p : List ℕ} (h : occurs [3, 2, 1] p) :
    ∃ i j k, i < j ∧ j < k ∧ k < p.length ∧
      p.getD k 0 < p.getD j 0 ∧ p.getD j 0 < p.getD i 0 := by
  obtain ⟨v, hv1, hv2, hv3⟩ := h
  have r : ([3, 2, 1] : List ℕ).foldr max 0 = 3 := rfl
  simp only [r] at hv1 hv2 hv3
  have a12 : v 1 < v 2 := hv1 1 (by omega) (by omega)
  have a23 : v 2 < v 3 := hv1 2 (by omega) (by omega)
  simp at hv3
  obtain ⟨i, j, k, hij, hjk, hk, hi, hj, hk'⟩ := sublist3_idx hv3
  exact ⟨i, j, k, hij, hjk, hk, by omega, by omega⟩

theorem occ1423 {p : List ℕ} (h : occurs [1, 4, 2, 3] p) :
    ∃ i j k t, i < j ∧ j < k ∧ k < t ∧ t < p.length ∧
      p.getD i 0 < p.getD k 0 ∧ p.getD k 0 < p.getD t 0 ∧ p.getD t 0 < p.getD j 0 := by
  obtain ⟨v, hv1, hv2, hv3⟩ := h
  have r : ([1, 4, 2, 3] : List ℕ).foldr max 0 = 4 := rfl
  simp only [r] at hv1 hv2 hv3
  have a12 : v 1 < v 2 := hv1 1 (by omega) (by omega)
  have a23 : v 2 < v 3 := hv1 2 (by omega) (by omega)
  have a34 : v 3 < v 4 := hv1 3 (by omega) (by omega)
  simp at hv3
  obtain ⟨i, j, k, t, hij, hjk, hkt, ht, hi, hj, hk, ht'⟩ := sublist4_idx hv3
  exact ⟨i, j, k, t, hij, hjk, hkt, ht, by omega, by omega, by omega⟩

theorem occ3124 {p : List ℕ} (h : occurs [3, 1, 2, 4] p) :
    ∃ i j k t, i < j ∧ j < k ∧ k < t ∧ t < p.length ∧
      p.getD j 0 < p.getD k 0 ∧ p.getD k 0 < p.getD i 0 ∧ p.getD i 0 < p.getD t 0 := by
  obtain ⟨v, hv1, hv2, hv3⟩ := h
  have r : ([3, 1, 2, 4] : List ℕ).foldr max 0 = 4 := rfl
  simp only [r] at hv1 hv2 hv3
  have a12 : v 1 < v 2 := hv1 1 (by omega) (by omega)
  have a23 : v 2 < v 3 := hv1 2 (by omega) (by omega)
  have a34 : v 3 < v 4 := hv1 3 (by omega) (by omega)
  simp at hv3
  obtain ⟨i, j, k, t, hij, hjk, hkt, ht, hi, hj, hk, ht'⟩ := sublist4_idx hv3
  exact ⟨i, j, k, t, hij, hjk, hkt, ht, by omega, by omega, by omega⟩

theorem mk321 {p : List ℕ} {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < p.length)
    (h1 : p.getD k 0 < p.getD j 0) (h2 : p.getD j 0 < p.getD i 0) : occurs [3, 2, 1] p := by
  refine ⟨fun r => if r = 1 then p.getD k 0 else if r = 2 then p.getD j 0 else p.getD i 0, ?_, ?_, ?_⟩
  · intro r hr hr3
    have : ([3, 2, 1] : List ℕ).foldr max 0 = 3 := rfl
    rw [this] at hr3
    interval_cases r <;> simp only [↓reduceIte, Nat.reduceEqDiff] <;> omega
  · intro r hr hr3
    have : ([3, 2, 1] : List ℕ).foldr max 0 = 3 := rfl
    rw [this] at hr3
    interval_cases r <;> simp
    · exact getD_mem (by omega)
    · exact getD_mem (by omega)
    · exact getD_mem (by omega)
  · simp [List.getD_eq_getElem?_getD]
    exact idx3_sublist hij hjk hk

theorem mk1423 {p : List ℕ} {i j k t : ℕ} (hij : i < j) (hjk : j < k) (hkt : k < t) (ht : t < p.length)
    (h1 : p.getD i 0 < p.getD k 0) (h2 : p.getD k 0 < p.getD t 0) (h3 : p.getD t 0 < p.getD j 0) :
    occurs [1, 4, 2, 3] p := by
  refine ⟨fun r => if r = 1 then p.getD i 0 else if r = 2 then p.getD k 0 else if r = 3 then p.getD t 0
    else p.getD j 0, ?_, ?_, ?_⟩
  · intro r hr hr3
    have : ([1, 4, 2, 3] : List ℕ).foldr max 0 = 4 := rfl
    rw [this] at hr3
    interval_cases r <;> simp only [↓reduceIte, Nat.reduceEqDiff] <;> omega
  · intro r hr hr3
    have : ([1, 4, 2, 3] : List ℕ).foldr max 0 = 4 := rfl
    rw [this] at hr3
    interval_cases r <;> simp
    · exact getD_mem (by omega)
    · exact getD_mem (by omega)
    · exact getD_mem (by omega)
    · exact getD_mem (by omega)
  · simp [List.getD_eq_getElem?_getD]
    exact idx4_sublist hij hjk hkt ht

theorem mk3124 {p : List ℕ} {i j k t : ℕ} (hij : i < j) (hjk : j < k) (hkt : k < t) (ht : t < p.length)
    (h1 : p.getD j 0 < p.getD k 0) (h2 : p.getD k 0 < p.getD i 0) (h3 : p.getD i 0 < p.getD t 0) :
    occurs [3, 1, 2, 4] p := by
  refine ⟨fun r => if r = 1 then p.getD j 0 else if r = 2 then p.getD k 0 else if r = 3 then p.getD i 0
    else p.getD t 0, ?_, ?_, ?_⟩
  · intro r hr hr3
    have : ([3, 1, 2, 4] : List ℕ).foldr max 0 = 4 := rfl
    rw [this] at hr3
    interval_cases r <;> simp only [↓reduceIte, Nat.reduceEqDiff] <;> omega
  · intro r hr hr3
    have : ([3, 1, 2, 4] : List ℕ).foldr max 0 = 4 := rfl
    rw [this] at hr3
    interval_cases r <;> simp
    · exact getD_mem (by omega)
    · exact getD_mem (by omega)
    · exact getD_mem (by omega)
    · exact getD_mem (by omega)
  · simp [List.getD_eq_getElem?_getD]
    exact idx4_sublist hij hjk hkt ht

theorem exists_idx {p : List ℕ} {x : ℕ} (hx : x ∈ p) : ∃ t, t < p.length ∧ p.getD t 0 = x := by
  obtain ⟨t, ht, h⟩ := List.mem_iff_getElem.mp hx
  exact ⟨t, ht, by rw [List.getD_eq_getElem _ _ ht]; exact h⟩

theorem range'_getD {a m t : ℕ} (ht : t < m) : (List.range' a m).getD t 0 = a + t := by
  have : t < (List.range' a m).length := by simpa using ht
  rw [List.getD_eq_getElem _ _ this, List.getElem_range'_1]

theorem cons_getD_zero (a : ℕ) (l : List ℕ) : (a :: l).getD 0 0 = a := rfl
theorem cons_getD_succ (a : ℕ) (l : List ℕ) (t : ℕ) : (a :: l).getD (t + 1) 0 = l.getD t 0 := rfl

theorem X_len (m : ℕ) (hm : 1 ≤ m) : (m :: List.range' 1 (m - 1)).length = m := by simp; omega

theorem X_getD (m : ℕ) (hm : 1 ≤ m) (t : ℕ) (ht : t < m) :
    (m :: List.range' 1 (m - 1)).getD t 0 = if t = 0 then m else t := by
  rcases t with _ | t
  · simp
  · rw [cons_getD_succ, range'_getD (by omega)]; simp; omega

theorem Y_len (m : ℕ) (hm : 4 ≤ m) : (3 :: 1 :: (List.range' 4 (m - 3) ++ [2])).length = m := by
  simp; omega

theorem Y_getD (m : ℕ) (hm : 4 ≤ m) (t : ℕ) (ht : t < m) :
    (3 :: 1 :: (List.range' 4 (m - 3) ++ [2])).getD t 0 =
      if t = 0 then 3 else if t = 1 then 1 else if t = m - 1 then 2 else t + 2 := by
  rcases t with _ | (_ | t)
  · simp
  · simp
  · simp only [List.getD_cons_succ]
    have hl : (List.range' 4 (m - 3)).length = m - 3 := by simp
    by_cases hc : t < m - 3
    · rw [List.getD_eq_getElem _ _ (by rw [List.length_append, hl]; omega), List.getElem_append_left (by omega),
        List.getElem_range'_1]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; omega
    · rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]
      have ht2 : t - (m - 3) = 0 := by omega
      rw [ht2]; simp; omega

theorem range'_concat' (a m : ℕ) : List.range' a (m + 1) = List.range' a m ++ [a + m] :=
  List.range'_1_concat.symm ▸ rfl

theorem X_perm (m : ℕ) (hm : 1 ≤ m) : (m :: List.range' 1 (m - 1)).Perm (List.range' 1 m) := by
  have h : List.range' 1 m = List.range' 1 (m - 1) ++ [m] := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [range'_concat']; congr 2; omega
  rw [h]
  show ([m] ++ List.range' 1 (m - 1)).Perm _
  exact (List.perm_append_comm).symm

theorem Y_perm (m : ℕ) (hm : 4 ≤ m) : (3 :: 1 :: (List.range' 4 (m - 3) ++ [2])).Perm (List.range' 1 m) := by
  have h1 : List.range' 1 m = 1 :: List.range' 2 (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega]
    rw [List.range'_succ]
  have h2 : List.range' 2 (m - 1) = 2 :: List.range' 3 (m - 2) := by
    conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega]
    rw [List.range'_succ]
  have h3 : List.range' 3 (m - 2) = 3 :: List.range' 4 (m - 3) := by
    conv_lhs => rw [show m - 2 = (m - 3) + 1 by omega]
    rw [List.range'_succ]
  rw [h1, h2, h3]
  have e1 : (3 :: 1 :: (List.range' 4 (m - 3) ++ [2])).Perm (3 :: 1 :: 2 :: List.range' 4 (m - 3)) := by
    refine List.Perm.cons _ (List.Perm.cons _ ?_)
    exact List.perm_append_comm
  have e2 : (3 :: 1 :: 2 :: List.range' 4 (m - 3)).Perm (1 :: 3 :: 2 :: List.range' 4 (m - 3)) :=
    List.Perm.swap _ _ _
  have e3 : (1 :: 3 :: 2 :: List.range' 4 (m - 3)).Perm (1 :: 2 :: 3 :: List.range' 4 (m - 3)) :=
    List.Perm.cons _ (List.Perm.swap _ _ _)
  exact e1.trans (e2.trans e3)

/-- The identity with a set of pairwise non-adjacent adjacent transpositions. -/
def IsReg (p : List ℕ) : Prop :=
  ∀ i, i < p.length →
    p.getD i 0 = i + 1 ∨
    (i + 1 < p.length ∧ p.getD i 0 = i + 2 ∧ p.getD (i + 1) 0 = i + 1) ∨
    (1 ≤ i ∧ p.getD i 0 = i ∧ p.getD (i - 1) 0 = i + 1)

def Av (n : ℕ) : Set (List ℕ) :=
  avoiders n [[3, 2, 1], [1, 4, 2, 3], [3, 1, 2, 4]]

theorem Av_iff {n : ℕ} {p : List ℕ} : p ∈ Av n ↔ p.Perm (List.range' 1 n) ∧ isFishburn p ∧
    ¬ occurs [3, 2, 1] p ∧ ¬ occurs [1, 4, 2, 3] p ∧ ¬ occurs [3, 1, 2, 4] p := by
  simp only [Av, avoiders, Set.mem_ofPred_eq, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq]

theorem reg_bounds {p : List ℕ} (h : IsReg p) {i : ℕ} (hi : i < p.length) :
    i ≤ p.getD i 0 ∧ p.getD i 0 ≤ i + 2 := by
  rcases h i hi with h1 | ⟨_, h1, _⟩ | ⟨_, h1, _⟩ <;> omega

/-- In a regular permutation every inversion is an adjacent descent of consecutive values. -/
theorem reg_inv {p : List ℕ} (h : IsReg p) {i j : ℕ} (hij : i < j) (hj : j < p.length)
    (hlt : p.getD j 0 < p.getD i 0) : j = i + 1 ∧ p.getD i 0 = p.getD j 0 + 1 := by
  have hi : i < p.length := by omega
  rcases h i hi with h1 | ⟨_, h1, h2⟩ | ⟨hi1, h1, h2⟩
  · rcases h j hj with g1 | ⟨_, g1, _⟩ | ⟨_, g1, _⟩ <;> omega
  · by_cases hji : j = i + 1
    · subst hji; omega
    · rcases h j hj with g1 | ⟨_, g1, _⟩ | ⟨_, g1, g2⟩
      · omega
      · omega
      · -- p_j = j, and j - 1 is the start of a swap, so j - 1 ≠ i, hence j ≥ i + 3
        omega
  · rcases h j hj with g1 | ⟨_, g1, _⟩ | ⟨_, g1, _⟩ <;> omega

theorem reg_no321 {p : List ℕ} (h : IsReg p) : ¬ occurs [3, 2, 1] p := by
  intro ho
  obtain ⟨i, j, k, hij, hjk, hk, h1, h2⟩ := occ321 ho
  obtain ⟨rfl, a⟩ := reg_inv h hij (by omega) (by omega)
  obtain ⟨rfl, b⟩ := reg_inv h hjk hk (by omega)
  have hk2 : i + 1 + 1 < p.length := by omega
  have hii : i + 1 + 1 = i + 2 := by omega
  rw [hii] at *
  have hb := reg_bounds h (show i < p.length by omega)
  have hb1 := reg_bounds h (show i + 1 < p.length by omega)
  rcases h (i + 2) hk2 with g1 | ⟨_, g1, _⟩ | ⟨_, g1, g2⟩
  · omega
  · omega
  · rw [show i + 2 - 1 = i + 1 by omega] at g2
    have hb := reg_bounds h (show i < p.length by omega)
    omega

theorem reg_no1423 {p : List ℕ} (h : IsReg p) : ¬ occurs [1, 4, 2, 3] p := by
  intro ho
  obtain ⟨i, j, k, t, hij, hjk, hkt, ht, h1, h2, h3⟩ := occ1423 ho
  have a := reg_inv h hjk (by omega) (by omega)
  have b := reg_inv h (show j < t by omega) ht (by omega)
  omega

theorem reg_no3124 {p : List ℕ} (h : IsReg p) : ¬ occurs [3, 1, 2, 4] p := by
  intro ho
  obtain ⟨i, j, k, t, hij, hjk, hkt, ht, h1, h2, h3⟩ := occ3124 ho
  have a := reg_inv h hij (by omega) (by omega)
  omega

theorem reg_fish {p : List ℕ} (h : IsReg p) : isFishburn p := by
  intro i j hij hj ⟨e1, e2⟩
  -- p_i < p_{i+1}, so position i is not the start of a swap
  have hi : i < p.length := by omega
  have hi1 : i + 1 < p.length := by omega
  have hinv : p.getD j 0 < p.getD i 0 := by omega
  rcases h i hi with h1 | ⟨_, h1, h2⟩ | ⟨hi', h1, h2⟩
  · -- p_i = i+1, so p_j = i. Position j > i+1, but value i sits at i-1, i or i+1.
    rcases h j hj with g1 | ⟨_, g1, _⟩ | ⟨_, g1, _⟩ <;> omega
  · omega
  · -- p_i = i, value p_j = i - 1 sits at most at position i
    rcases h j hj with g1 | ⟨_, g1, _⟩ | ⟨_, g1, _⟩ <;> omega

theorem perm_nodup {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n)) : p.Nodup :=
  hp.nodup_iff.mpr List.nodup_range'

theorem shift_getD (c : ℕ) (q : List ℕ) (t : ℕ) : (q.map (· + c)).getD t 0 = if t < q.length then q.getD t 0 + c else 0 := by
  by_cases ht : t < q.length
  · rw [ite_eq_left ht, List.getD_eq_getElem _ _ (by simpa using ht), List.getD_eq_getElem _ _ ht,
      List.getElem_map]
  · rw [ite_eq_right ht, List.getD_eq_default _ _ (by simpa using ht)]

theorem tail_getD (a : ℕ) (q : List ℕ) (t : ℕ) : q.getD t 0 = (a :: q).getD (t + 1) 0 := rfl

/-- Removing the first entry 1 and decreasing the others by one. -/
def dropHead (p : List ℕ) : List ℕ := p.tail.map (· - 1)

/-- Removing the first two entries and decreasing the others by two. -/
def dropTwo (p : List ℕ) : List ℕ := p.tail.tail.map (· - 2)

theorem map_sub_getD (c : ℕ) (q : List ℕ) (t : ℕ) (ht : t < q.length) :
    (q.map (· - c)).getD t 0 = q.getD t 0 - c := by
  rw [List.getD_eq_getElem _ _ (by simpa using ht), List.getD_eq_getElem _ _ ht, List.getElem_map]

theorem map_add_range'' (a n c : ℕ) : (List.range' a n).map (· + c) = List.range' (a + c) n := by
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    rw [List.getElem_map, List.getElem_range'_1, List.getElem_range'_1]
    omega

theorem dropHead_getD (a : ℕ) (q : List ℕ) (hq : ∀ x ∈ q, 2 ≤ x) (t : ℕ) (ht : t < q.length) :
    (dropHead (a :: q)).getD t 0 + 1 = (a :: q).getD (t + 1) 0 := by
  simp only [dropHead, List.tail_cons]
  rw [map_sub_getD 1 q t ht, ← tail_getD a, List.getD_eq_getElem _ _ ht]
  have := hq _ (List.getElem_mem ht)
  omega

theorem dropTwo_getD (a b : ℕ) (q : List ℕ) (hq : ∀ x ∈ q, 3 ≤ x) (t : ℕ) (ht : t < q.length) :
    (dropTwo (a :: b :: q)).getD t 0 + 2 = (a :: b :: q).getD (t + 2) 0 := by
  simp only [dropTwo, List.tail_cons]
  rw [map_sub_getD 2 q t ht, List.getD_eq_getElem _ _ ht]
  have := hq _ (List.getElem_mem ht)
  show q[t] - 2 + 2 = (b :: q).getD (t + 1) 0
  rw [← tail_getD b, List.getD_eq_getElem _ _ ht]
  omega

theorem shiftUp_perm {n c : ℕ} {q : List ℕ} (hq : q.Perm (List.range' 1 n)) :
    (q.map (· + c)).Perm (List.range' (1 + c) n) := by
  have := hq.map (· + c)
  rwa [map_add_range''] at this

theorem cons_one_perm {n : ℕ} {q : List ℕ} (hq : q.Perm (List.range' 1 n)) :
    (1 :: q.map (· + 1)).Perm (List.range' 1 (n + 1)) := by
  rw [List.range'_succ]
  exact List.Perm.cons _ (shiftUp_perm hq)

theorem cons_two_one_perm {n : ℕ} {q : List ℕ} (hq : q.Perm (List.range' 1 n)) :
    (2 :: 1 :: q.map (· + 2)).Perm (List.range' 1 (n + 2)) := by
  rw [show n + 2 = (n + 1) + 1 by omega, List.range'_succ, List.range'_succ]
  refine (List.Perm.swap 1 2 _).trans (List.Perm.cons _ (List.Perm.cons _ ?_))
  exact shiftUp_perm hq

theorem tail_vals {n : ℕ} {a : ℕ} {q : List ℕ} (hp : (a :: q).Perm (List.range' 1 n)) :
    ∀ x ∈ q, 1 ≤ x ∧ x ≤ n := by
  intro x hx
  exact (mem_perm_range' hp x).mp (List.mem_cons_of_mem _ hx)


theorem perm_range'_of {m : ℕ} {r : List ℕ} (hnd : r.Nodup) (hlen : r.length = m)
    (hmem : ∀ x ∈ r, 1 ≤ x ∧ x ≤ m) : r.Perm (List.range' 1 m) := by
  have hsub : r.toFinset ⊆ (List.range' 1 m).toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx ⊢
    rw [List.mem_range'_1]
    have := hmem x hx
    omega
  have hcard : (List.range' 1 m).toFinset.card ≤ r.toFinset.card := by
    rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup List.nodup_range', hlen]
    simp
  have heq := Finset.eq_of_subset_of_card_le hsub hcard
  exact (List.perm_ext_iff_of_nodup hnd List.nodup_range').mpr (fun x => by
    rw [← List.mem_toFinset, ← List.mem_toFinset, heq])

theorem head_ne_of_mem_tail {a : ℕ} {q : List ℕ} (hnd : (a :: q).Nodup) : ∀ x ∈ q, x ≠ a := by
  intro x hx h; subst h; exact (List.nodup_cons.mp hnd).1 hx

theorem dropHead_perm {n : ℕ} (hn : 1 ≤ n) {q : List ℕ} (hp : (1 :: q).Perm (List.range' 1 n)) :
    (dropHead (1 :: q)).Perm (List.range' 1 (n - 1)) ∧ ∀ t, t < q.length →
      (dropHead (1 :: q)).getD t 0 + 1 = q.getD t 0 := by
  have hnd : (1 :: q).Nodup := perm_nodup hp
  have hq2 : ∀ x ∈ q, 2 ≤ x := by
    intro x hx
    have h1 := (tail_vals hp x hx).1
    have := head_ne_of_mem_tail hnd x hx
    omega
  have hget : ∀ t, t < q.length → (dropHead (1 :: q)).getD t 0 + 1 = q.getD t 0 :=
    fun t ht => by rw [dropHead_getD 1 q hq2 t ht]; rfl
  refine ⟨perm_range'_of ?_ ?_ ?_, hget⟩
  · simp only [dropHead, List.tail_cons]
    refine List.Nodup.map_on ?_ (List.nodup_cons.mp hnd).2
    intro x hx y hy hxy
    have hx2 := hq2 x hx
    have hy2 := hq2 y hy
    omega
  · have := len_perm_range' hp
    simp [dropHead] at this ⊢
    omega
  · intro x hx
    simp only [dropHead, List.tail_cons] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy1 := tail_vals hp y hy
    have hy2 := hq2 y hy
    have hyn : y ≤ n := hy1.2
    have hn1 : 1 ≤ n := hn
    have hlen := len_perm_range' hp
    simp at hlen
    omega

theorem dropTwo_perm {n : ℕ} (hn : 2 ≤ n) {q : List ℕ} (hp : (2 :: 1 :: q).Perm (List.range' 1 n)) :
    (dropTwo (2 :: 1 :: q)).Perm (List.range' 1 (n - 2)) ∧ ∀ t, t < q.length →
      (dropTwo (2 :: 1 :: q)).getD t 0 + 2 = q.getD t 0 := by
  have hnd : (2 :: 1 :: q).Nodup := perm_nodup hp
  have hq3 : ∀ x ∈ q, 3 ≤ x := by
    intro x hx
    have h1 := (mem_perm_range' hp x).mp (by simp [hx])
    have h2 : x ≠ 2 := head_ne_of_mem_tail hnd x (by simp [hx])
    have h1' : x ≠ 1 := by
      intro h; subst h
      exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hx
    omega
  have hget : ∀ t, t < q.length → (dropTwo (2 :: 1 :: q)).getD t 0 + 2 = q.getD t 0 :=
    fun t ht => by rw [dropTwo_getD 2 1 q hq3 t ht]; rfl
  refine ⟨perm_range'_of ?_ ?_ ?_, hget⟩
  · simp only [dropTwo, List.tail_cons]
    refine List.Nodup.map_on ?_ (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).2
    intro x hx y hy hxy
    have hx2 := hq3 x hx
    have hy2 := hq3 y hy
    omega
  · have := len_perm_range' hp
    simp [dropTwo] at this ⊢
    omega
  · intro x hx
    simp only [dropTwo, List.tail_cons] at hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    have hy1 := (mem_perm_range' hp y).mp (by simp [hy])
    have hy3 := hq3 y hy
    omega

theorem getD_tail' (a : ℕ) (q : List ℕ) (t : ℕ) : (a :: q).getD (t + 1) 0 = q.getD t 0 := rfl

/-- The standardized tail of an avoider starting with 1 is an avoider. -/
theorem dropHead_av {n : ℕ} (hn : 1 ≤ n) {q : List ℕ} (hp : (1 :: q) ∈ Av n) :
    dropHead (1 :: q) ∈ Av (n - 1) := by
  rw [Av_iff] at hp ⊢
  obtain ⟨hperm, hfish, h321, h1423, h3124⟩ := hp
  obtain ⟨hperm', hget⟩ := dropHead_perm hn hperm
  set r := dropHead (1 :: q) with hr
  have hlen : r.length = q.length := by simp [hr, dropHead]
  have hg : ∀ t, t < r.length → r.getD t 0 + 1 = (1 :: q).getD (t + 1) 0 := by
    intro t ht; rw [getD_tail']; exact hget t (by omega)
  refine ⟨hperm', ?_, ?_, ?_, ?_⟩
  · intro i j hij hj ⟨e1, e2⟩
    apply hfish (i + 1) (j + 1) (by omega) (by simp; omega)
    have a1 := hg i (by omega)
    have a2 := hg j hj
    have a3 := hg (i + 1) (by omega)
    rw [show i + 1 + 1 = i + 1 + 1 from rfl]
    refine ⟨by omega, by omega⟩
  · intro ho
    apply h321
    obtain ⟨i, j, k, hij, hjk, hk, c1, c2⟩ := occ321 ho
    apply mk321 (i := i + 1) (j := j + 1) (k := k + 1) (by omega) (by omega) (by simp; omega)
    · have := hg i (by omega); have := hg j (by omega); have := hg k hk; omega
    · have := hg i (by omega); have := hg j (by omega); omega
  · intro ho
    apply h1423
    obtain ⟨i, j, k, t, hij, hjk, hkt, ht, c1, c2, c3⟩ := occ1423 ho
    apply mk1423 (i := i + 1) (j := j + 1) (k := k + 1) (t := t + 1) (by omega) (by omega) (by omega)
      (by simp; omega)
    · have := hg i (by omega); have := hg k (by omega); omega
    · have := hg k (by omega); have := hg t ht; omega
    · have := hg t ht; have := hg j (by omega); omega
  · intro ho
    apply h3124
    obtain ⟨i, j, k, t, hij, hjk, hkt, ht, c1, c2, c3⟩ := occ3124 ho
    apply mk3124 (i := i + 1) (j := j + 1) (k := k + 1) (t := t + 1) (by omega) (by omega) (by omega)
      (by simp; omega)
    · have := hg j (by omega); have := hg k (by omega); omega
    · have := hg k (by omega); have := hg i (by omega); omega
    · have := hg i (by omega); have := hg t ht; omega

/-- The standardized remainder of an avoider starting with 2, 1 is an avoider. -/
theorem dropTwo_av {n : ℕ} (hn : 2 ≤ n) {q : List ℕ} (hp : (2 :: 1 :: q) ∈ Av n) :
    dropTwo (2 :: 1 :: q) ∈ Av (n - 2) := by
  rw [Av_iff] at hp ⊢
  obtain ⟨hperm, hfish, h321, h1423, h3124⟩ := hp
  obtain ⟨hperm', hget⟩ := dropTwo_perm hn hperm
  set r := dropTwo (2 :: 1 :: q) with hr
  have hlen : r.length = q.length := by simp [hr, dropTwo]
  have hg : ∀ t, t < r.length → r.getD t 0 + 2 = (2 :: 1 :: q).getD (t + 2) 0 := by
    intro t ht; rw [getD_tail', getD_tail']; exact hget t (by omega)
  refine ⟨hperm', ?_, ?_, ?_, ?_⟩
  · intro i j hij hj ⟨e1, e2⟩
    apply hfish (i + 2) (j + 2) (by omega) (by simp; omega)
    have a1 := hg i (by omega)
    have a2 := hg j hj
    have a3 := hg (i + 1) (by omega)
    rw [show i + 2 + 1 = i + 1 + 2 by omega]
    refine ⟨by omega, by omega⟩
  · intro ho
    apply h321
    obtain ⟨i, j, k, hij, hjk, hk, c1, c2⟩ := occ321 ho
    apply mk321 (i := i + 2) (j := j + 2) (k := k + 2) (by omega) (by omega) (by simp; omega)
    · have := hg j (by omega); have := hg k hk; omega
    · have := hg i (by omega); have := hg j (by omega); omega
  · intro ho
    apply h1423
    obtain ⟨i, j, k, t, hij, hjk, hkt, ht, c1, c2, c3⟩ := occ1423 ho
    apply mk1423 (i := i + 2) (j := j + 2) (k := k + 2) (t := t + 2) (by omega) (by omega) (by omega)
      (by simp; omega)
    · have := hg i (by omega); have := hg k (by omega); omega
    · have := hg k (by omega); have := hg t ht; omega
    · have := hg t ht; have := hg j (by omega); omega
  · intro ho
    apply h3124
    obtain ⟨i, j, k, t, hij, hjk, hkt, ht, c1, c2, c3⟩ := occ3124 ho
    apply mk3124 (i := i + 2) (j := j + 2) (k := k + 2) (t := t + 2) (by omega) (by omega) (by omega)
      (by simp; omega)
    · have := hg j (by omega); have := hg k (by omega); omega
    · have := hg k (by omega); have := hg i (by omega); omega
    · have := hg i (by omega); have := hg t ht; omega


theorem one_near_front {n : ℕ} (hn : 1 ≤ n) {p : List ℕ} (hp : p ∈ Av n) :
    p.getD 0 0 = 1 ∨ p.getD 1 0 = 1 := by
  rw [Av_iff] at hp
  obtain ⟨hperm, hfish, h321, h1423, h3124⟩ := hp
  have hlen := len_perm_range' hperm
  have hnd := perm_nodup hperm
  obtain ⟨t, ht, ht1⟩ := exists_idx ((mem_perm_range' hperm 1).mpr ⟨le_rfl, hn⟩)
  by_cases ht0 : t = 0
  · left; subst ht0; exact ht1
  by_cases htt : t = 1
  · right; subst htt; exact ht1
  exfalso
  have ht2 : 2 ≤ t := by omega
  have hpre : ∀ a b, a < b → b < t → p.getD a 0 < p.getD b 0 := by
    intro a b hab hbt
    by_contra hc
    have hc : p.getD b 0 ≤ p.getD a 0 := by omega
    have hne : p.getD a 0 ≠ p.getD b 0 := fun h => by
      have := getD_inj hnd (by omega) (by omega) h; omega
    apply h321
    apply mk321 (i := a) (j := b) (k := t) hab hbt ht
    · rw [ht1]
      have hb := (mem_perm_range' hperm _).mp (getD_mem (show b < p.length by omega))
      have hbn : p.getD b 0 ≠ 1 := by
        intro h; have := getD_inj hnd (show b < p.length by omega) ht (h.trans ht1.symm); omega
      omega
    · omega
  have h01 : p.getD 0 0 < p.getD 1 0 := hpre 0 1 (by omega) (by omega)
  have hp0 : 2 ≤ p.getD 0 0 := by
    have := (mem_perm_range' hperm _).mp (getD_mem (show 0 < p.length by omega))
    have hne : p.getD 0 0 ≠ 1 := by
      intro h; have := getD_inj hnd (show 0 < p.length by omega) ht (by omega); omega
    omega
  have hp0n := (mem_perm_range' hperm _).mp (getD_mem (show 0 < p.length by omega))
  obtain ⟨j, hj, hjd⟩ := exists_idx ((mem_perm_range' hperm (p.getD 0 0 - 1)).mpr
    ⟨by omega, by omega⟩)
  have hj0 : j ≠ 0 := by
    intro h; subst h; omega
  have hj1 : j ≠ 1 := by
    intro h; subst h
    have hh : p.getD 1 0 + 1 = p.getD 0 0 := by omega
    omega
  have hjt : t ≤ j := by
    by_contra hc
    have hc : j < t := by omega
    have := hpre 0 j (by omega) hc
    have hle : p.getD j 0 < p.getD 0 0 := by omega
    omega
  have e1 : p.getD 0 0 = p.getD j 0 + 1 := by rw [hjd]; omega
  have e2 : p.getD j 0 + 1 < p.getD (0 + 1) 0 := by
    by_cases hjt' : t = j
    · subst hjt'; rw [ht1]; show _ < p.getD 1 0; omega
    · have hlt : p.getD t 0 < p.getD j 0 := by
        by_contra hc
        have hc : p.getD j 0 ≤ p.getD t 0 := by omega
        rw [ht1] at hc
        have hb := (mem_perm_range' hperm _).mp (getD_mem hj)
        have : p.getD j 0 = 1 := by omega
        have := getD_inj hnd hj ht (this.trans ht1.symm)
        omega
      rw [ht1] at hlt
      show _ < p.getD 1 0; omega
  have e2' : p.getD j 0 + 1 < p.getD 1 0 := by simpa using e2
  exact hfish 0 j (by omega) hj ⟨e1, e2'⟩

/-- If the second entry is 1, the first entry is at least 2. -/
theorem front_ge_two {n : ℕ} {a : ℕ} {q : List ℕ} (hp : (a :: 1 :: q).Perm (List.range' 1 n)) :
    2 ≤ a ∧ n = q.length + 2 ∧ ∀ x ∈ q, 2 ≤ x ∧ x ≤ n ∧ x ≠ a := by
  have hlen := len_perm_range' hp
  simp at hlen
  have hnd := perm_nodup hp
  have ha := (mem_perm_range' hp a).mp (by simp)
  have hne : a ≠ 1 := by
    intro h; subst h
    exact (List.nodup_cons.mp hnd).1 (by simp)
  refine ⟨by omega, by omega, ?_⟩
  intro x hx
  have hx1 := (mem_perm_range' hp x).mp (by simp [hx])
  have hx2 : x ≠ 1 := by
    intro h; subst h
    exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hx
  have hxa : x ≠ a := by
    intro h; subst h
    exact (List.nodup_cons.mp hnd).1 (by simp [hx])
  omega


theorem getD_cons2 (a b : ℕ) (q : List ℕ) (t : ℕ) : (a :: b :: q).getD (t + 2) 0 = q.getD t 0 := rfl

theorem X_av {n : ℕ} (hn : 2 ≤ n) : (n :: List.range' 1 (n - 1)) ∈ Av n := by
  rw [Av_iff]
  have hlen := X_len n (by omega)
  have hg := X_getD n (by omega)
  refine ⟨X_perm n (by omega), ?_, ?_, ?_, ?_⟩
  · intro i j hij hj ⟨e1, e2⟩
    rw [hlen] at hj
    have g1 := hg i (by omega); have g2 := hg (i+1) (by omega); have g3 := hg j hj
    rw [g1, g3] at e1; rw [g3, g2] at e2
    first | omega | ((try split_ifs at e1) <;> (try split_ifs at e2) <;> omega) | ((try split_ifs at c1) <;> (try split_ifs at c2) <;> (try split_ifs at c3) <;> omega)
  · intro ho
    obtain ⟨i, j, k, hij, hjk, hk, c1, c2⟩ := occ321 ho
    rw [hlen] at hk
    have g1 := hg i (by omega); have g2 := hg j (by omega); have g3 := hg k hk
    rw [g3, g2] at c1; rw [g2, g1] at c2
    first | omega | ((try split_ifs at e1) <;> (try split_ifs at e2) <;> omega) | ((try split_ifs at c1) <;> (try split_ifs at c2) <;> (try split_ifs at c3) <;> omega)
  · intro ho
    obtain ⟨i, j, k, t, hij, hjk, hkt, ht, c1, c2, c3⟩ := occ1423 ho
    rw [hlen] at ht
    have g1 := hg i (by omega); have g2 := hg j (by omega); have g3 := hg k (by omega)
    have g4 := hg t ht
    rw [g1, g3] at c1; rw [g3, g4] at c2; rw [g4, g2] at c3
    first | omega | ((try split_ifs at e1) <;> (try split_ifs at e2) <;> omega) | ((try split_ifs at c1) <;> (try split_ifs at c2) <;> (try split_ifs at c3) <;> omega)
  · intro ho
    obtain ⟨i, j, k, t, hij, hjk, hkt, ht, c1, c2, c3⟩ := occ3124 ho
    rw [hlen] at ht
    have g1 := hg i (by omega); have g2 := hg j (by omega); have g3 := hg k (by omega)
    have g4 := hg t ht
    rw [g2, g3] at c1; rw [g3, g1] at c2; rw [g1, g4] at c3
    first | omega | ((try split_ifs at e1) <;> (try split_ifs at e2) <;> omega) | ((try split_ifs at c1) <;> (try split_ifs at c2) <;> (try split_ifs at c3) <;> omega)

theorem Y_av {n : ℕ} (hn : 4 ≤ n) : (3 :: 1 :: (List.range' 4 (n - 3) ++ [2])) ∈ Av n := by
  rw [Av_iff]
  have hlen := Y_len n hn
  have hg := Y_getD n hn
  refine ⟨Y_perm n hn, ?_, ?_, ?_, ?_⟩
  · intro i j hij hj ⟨e1, e2⟩
    rw [hlen] at hj
    have g1 := hg i (by omega); have g2 := hg (i+1) (by omega); have g3 := hg j hj
    rw [g1, g3] at e1; rw [g3, g2] at e2
    first | omega | ((try split_ifs at e1) <;> (try split_ifs at e2) <;> omega) | ((try split_ifs at c1) <;> (try split_ifs at c2) <;> (try split_ifs at c3) <;> omega)
  · intro ho
    obtain ⟨i, j, k, hij, hjk, hk, c1, c2⟩ := occ321 ho
    rw [hlen] at hk
    have g1 := hg i (by omega); have g2 := hg j (by omega); have g3 := hg k hk
    rw [g3, g2] at c1; rw [g2, g1] at c2
    first | omega | ((try split_ifs at e1) <;> (try split_ifs at e2) <;> omega) | ((try split_ifs at c1) <;> (try split_ifs at c2) <;> (try split_ifs at c3) <;> omega)
  · intro ho
    obtain ⟨i, j, k, t, hij, hjk, hkt, ht, c1, c2, c3⟩ := occ1423 ho
    rw [hlen] at ht
    have g1 := hg i (by omega); have g2 := hg j (by omega); have g3 := hg k (by omega)
    have g4 := hg t ht
    rw [g1, g3] at c1; rw [g3, g4] at c2; rw [g4, g2] at c3
    first | omega | ((try split_ifs at e1) <;> (try split_ifs at e2) <;> omega) | ((try split_ifs at c1) <;> (try split_ifs at c2) <;> (try split_ifs at c3) <;> omega)
  · intro ho
    obtain ⟨i, j, k, t, hij, hjk, hkt, ht, c1, c2, c3⟩ := occ3124 ho
    rw [hlen] at ht
    have g1 := hg i (by omega); have g2 := hg j (by omega); have g3 := hg k (by omega)
    have g4 := hg t ht
    rw [g2, g3] at c1; rw [g3, g1] at c2; rw [g1, g4] at c3
    have hv : ∀ a, a < n →
        ((3 :: 1 :: (List.range' 4 (n - 3) ++ [2])).getD a 0 = 3 ∧ a = 0) ∨
        ((3 :: 1 :: (List.range' 4 (n - 3) ++ [2])).getD a 0 = 1 ∧ a = 1) ∨
        ((3 :: 1 :: (List.range' 4 (n - 3) ++ [2])).getD a 0 = 2 ∧ a = n - 1) ∨
        ((3 :: 1 :: (List.range' 4 (n - 3) ++ [2])).getD a 0 = a + 2 ∧ a ≠ 0 ∧ a ≠ 1 ∧ a ≠ n - 1) := by
      intro a ha
      rw [hg a ha]
      by_cases h0 : a = 0
      · left; rw [ite_eq_left h0]; exact ⟨rfl, h0⟩
      · by_cases h1 : a = 1
        · right; left; rw [ite_eq_right h0, ite_eq_left h1]; exact ⟨rfl, h1⟩
        · by_cases h2 : a = n - 1
          · right; right; left; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_left h2]; exact ⟨rfl, h2⟩
          · right; right; right; rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2]; exact ⟨rfl, h0, h1, h2⟩
    have hbi := hv i (by omega)
    have hbj := hv j (by omega)
    have hbk := hv k (by omega)
    have hbt := hv t (by omega)
    rcases hbi with ⟨e, p⟩ | ⟨e, p⟩ | ⟨e, p⟩ | ⟨e, p, p1, p2⟩ <;>
    rcases hbj with ⟨e', p'⟩ | ⟨e', p'⟩ | ⟨e', p'⟩ | ⟨e', p', p1', p2'⟩ <;>
    rcases hbk with ⟨e'', p''⟩ | ⟨e'', p''⟩ | ⟨e'', p''⟩ | ⟨e'', p'', p1'', p2''⟩ <;>
    rcases hbt with ⟨e3, p3⟩ | ⟨e3, p3⟩ | ⟨e3, p3⟩ | ⟨e3, p3, p13, p23⟩ <;>
    all_goals (try subst_vars)
    all_goals omega

theorem reg_av {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n)) (hr : IsReg p) : p ∈ Av n := by
  rw [Av_iff]
  exact ⟨hp, reg_fish hr, reg_no321 hr, reg_no1423 hr, reg_no3124 hr⟩

-- Prepending to regular permutations

theorem cons_one_getD (r : List ℕ) (t : ℕ) (ht : t < r.length) :
    (1 :: r.map (· + 1)).getD (t + 1) 0 = r.getD t 0 + 1 := by
  rw [cons_getD_succ, shift_getD, ite_eq_left ht]

theorem cons_two_one_getD (r : List ℕ) (t : ℕ) (ht : t < r.length) :
    (2 :: 1 :: r.map (· + 2)).getD (t + 2) 0 = r.getD t 0 + 2 := by
  rw [getD_cons2, shift_getD, ite_eq_left ht]

theorem reg_cons_one {n : ℕ} {r : List ℕ} (hr : r.Perm (List.range' 1 n)) (hreg : IsReg r) :
    IsReg (1 :: r.map (· + 1)) := by
  have hlen := len_perm_range' hr
  have hL : (1 :: r.map (· + 1)).length = n + 1 := by simp [hlen]
  intro i hi
  rw [hL] at hi
  rcases i with _ | i
  · left; rfl
  · have hi' : i < r.length := by omega
    have e0 := cons_one_getD r i hi'
    rcases hreg i hi' with h1 | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
    · left; rw [e0]; omega
    · right; left
      have e1 := cons_one_getD r (i + 1) (by omega)
      refine ⟨by rw [hL]; omega, by rw [e0]; omega, ?_⟩
      rw [show i + 1 + 1 = (i + 1) + 1 by omega, e1]; omega
    · right; right
      have e1 := cons_one_getD r (i - 1) (by omega)
      refine ⟨by omega, by rw [e0]; omega, ?_⟩
      rw [show i + 1 - 1 = (i - 1) + 1 by omega, e1]; omega

theorem reg_cons_two_one {n : ℕ} {r : List ℕ} (hr : r.Perm (List.range' 1 n)) (hreg : IsReg r) :
    IsReg (2 :: 1 :: r.map (· + 2)) := by
  have hlen := len_perm_range' hr
  have hL : (2 :: 1 :: r.map (· + 2)).length = n + 2 := by simp [hlen]
  intro i hi
  rw [hL] at hi
  rcases i with _ | (_ | i)
  · right; left; exact ⟨by rw [hL]; omega, rfl, rfl⟩
  · right; right; exact ⟨by omega, rfl, rfl⟩
  · have hi' : i < r.length := by omega
    have e0 := cons_two_one_getD r i hi'
    rcases hreg i hi' with h1 | ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩
    · left; rw [e0]; omega
    · right; left
      have e1 := cons_two_one_getD r (i + 1) (by omega)
      refine ⟨by rw [hL]; omega, by rw [e0]; omega, ?_⟩
      rw [show i + 2 + 1 = (i + 1) + 2 by omega, e1]; omega
    · right; right
      have e1 := cons_two_one_getD r (i - 1) (by omega)
      refine ⟨by omega, by rw [e0]; omega, ?_⟩
      rw [show i + 2 - 1 = (i - 1) + 2 by omega, e1]; omega

theorem dropHead_eq (q : List ℕ) (hq : ∀ x ∈ q, 2 ≤ x) :
    dropHead (1 :: q) = q.map (· - 1) ∧ (dropHead (1 :: q)).map (· + 1) = q := by
  constructor
  · simp [dropHead]
  · simp only [dropHead, List.tail_cons, List.map_map]
    conv_rhs => rw [← List.map_id q]
    apply List.map_congr_left
    intro x hx
    have := hq x hx
    simp
    omega

theorem dropTwo_eq (q : List ℕ) (hq : ∀ x ∈ q, 3 ≤ x) :
    (dropTwo (2 :: 1 :: q)).map (· + 2) = q := by
  simp only [dropTwo, List.tail_cons, List.map_map]
  conv_rhs => rw [← List.map_id q]
  apply List.map_congr_left
  intro x hx
  have := hq x hx
  simp
  omega

-- Exceptional tails cannot be prepended

theorem len_one_X {m : ℕ} (hm : 1 ≤ m) : (1 :: (m :: List.range' 1 (m - 1)).map (· + 1)).length = m + 1 := by
  simp; omega
theorem len_one_Y {m : ℕ} (hm : 3 ≤ m) : (1 :: (3 :: 1 :: (List.range' 4 (m - 3) ++ [2])).map (· + 1)).length = m + 1 := by
  simp; omega

theorem not_av_one_X {m : ℕ} (hm : 3 ≤ m) : (1 :: (m :: List.range' 1 (m - 1)).map (· + 1)) ∉ Av (m + 1) := by
  intro hp
  rw [Av_iff] at hp
  obtain ⟨hperm, hfish, h321, h1423, h3124⟩ := hp
  apply h1423
  have hlen := len_one_X (show 1 ≤ m by omega)
  have hX := X_getD m (by omega)
  have g : ∀ t, t < m → (1 :: (m :: List.range' 1 (m - 1)).map (· + 1)).getD (t + 1) 0 =
      (if t = 0 then m else t) + 1 := by
    intro t ht; have hlen' : (m :: List.range' 1 (m - 1)).length = m := X_len m (by omega)
    rw [cons_one_getD _ t (by omega), hX t ht]
  refine mk1423 (i := 0) (j := 1) (k := 2) (t := 3) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_
  · have a := g 1 (by omega); have b := g 0 (by omega)
    rw [ite_eq_right (by omega)] at a; rw [ite_eq_left rfl] at b
    simp only [cons_getD_zero]
    try simp only [Nat.reduceAdd]
    try rw [a, b]
    try rw [a]
    try rw [b]
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)]
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)] at a
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)] at b
    omega
  · have a := g 1 (by omega); have b := g 2 (by omega)
    rw [ite_eq_right (by omega)] at a b
    try simp only [Nat.reduceAdd]
    try rw [a, b]
    try rw [a]
    try rw [b]
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)]
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)] at a
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)] at b
    omega
  · have a := g 2 (by omega); have b := g 0 (by omega)
    rw [ite_eq_right (by omega)] at a; rw [ite_eq_left rfl] at b
    try simp only [Nat.reduceAdd]
    try rw [a, b]
    try rw [a]
    try rw [b]
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)]
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)] at a
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)] at b
    omega

theorem not_av_one_Y {m : ℕ} (hm : 4 ≤ m) :
    (1 :: (3 :: 1 :: (List.range' 4 (m - 3) ++ [2])).map (· + 1)) ∉ Av (m + 1) := by
  intro hp
  rw [Av_iff] at hp
  obtain ⟨hperm, hfish, h321, h1423, h3124⟩ := hp
  apply h1423
  have hlen := len_one_Y (show 3 ≤ m by omega)
  have hY := Y_getD m hm
  have g : ∀ t, t < m → (1 :: (3 :: 1 :: (List.range' 4 (m - 3) ++ [2])).map (· + 1)).getD (t + 1) 0 =
      (if t = 0 then 3 else if t = 1 then 1 else if t = m - 1 then 2 else t + 2) + 1 := by
    intro t ht; have hlen' : (3 :: 1 :: (List.range' 4 (m - 3) ++ [2])).length = m := Y_len m hm
    rw [cons_one_getD _ t (by omega), hY t ht]
  refine mk1423 (i := 0) (j := 1) (k := 2) (t := m) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_
  · have a := g 1 (by omega); have b := g 0 (by omega)
    simp only [Nat.reduceEqDiff, ↓reduceIte] at a b
    simp only [cons_getD_zero]
    try simp only [Nat.reduceAdd]
    try rw [a, b]
    try rw [a]
    try rw [b]
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)]
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)] at a
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)] at b
    omega
  · have a := g 1 (by omega); have b := g (m - 1) (by omega)
    simp only [Nat.reduceEqDiff, ↓reduceIte] at a b
    rw [ite_eq_right (by omega)] at b
    rw [show m - 1 + 1 = m by omega] at b
    try simp only [Nat.reduceAdd]
    try rw [a, b]
    try rw [a]
    try rw [b]
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)]
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)] at a
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)] at b
    omega
  · have a := g (m - 1) (by omega); have b := g 0 (by omega)
    simp only [Nat.reduceEqDiff, ↓reduceIte] at a b
    rw [ite_eq_right (by omega)] at a
    rw [show m - 1 + 1 = m by omega] at a
    try simp only [Nat.reduceAdd]
    try rw [a, b]
    try rw [a]
    try rw [b]
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)]
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)] at a
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)] at b
    omega

theorem not_av_two_X {m : ℕ} (hm : 3 ≤ m) :
    (2 :: 1 :: (m :: List.range' 1 (m - 1)).map (· + 2)) ∉ Av (m + 2) := by
  intro hp
  rw [Av_iff] at hp
  obtain ⟨hperm, hfish, h321, h1423, h3124⟩ := hp
  apply h1423
  have hX := X_getD m (by omega)
  have g : ∀ t, t < m → (2 :: 1 :: (m :: List.range' 1 (m - 1)).map (· + 2)).getD (t + 2) 0 =
      (if t = 0 then m else t) + 2 := by
    intro t ht; have hlen' : (m :: List.range' 1 (m - 1)).length = m := X_len m (by omega)
    rw [cons_two_one_getD _ t (by omega), hX t ht]
  refine mk1423 (i := 1) (j := 2) (k := 3) (t := 4) (by omega) (by omega) (by omega) (by simp; omega) ?_ ?_ ?_
  · have a := g 1 (by omega)
    rw [ite_eq_right (by omega)] at a
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    try simp only [Nat.reduceAdd]
    try rw [a]
    simp only [getD_cons2] at a; try rw [show (1 + 2 : ℕ) = 3 from rfl] at a; rw [a]; omega
  · have a := g 1 (by omega); have b := g 2 (by omega)
    rw [ite_eq_right (by omega)] at a b
    try simp only [Nat.reduceAdd]
    try rw [a, b]
    try rw [a]
    try rw [b]
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)]
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)] at a
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)] at b
    omega
  · have a := g 2 (by omega); have b := g 0 (by omega)
    rw [ite_eq_right (by omega)] at a; rw [ite_eq_left rfl] at b
    try simp only [Nat.reduceAdd]
    try rw [a, b]
    try rw [a]
    try rw [b]
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)]
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)] at a
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)] at b
    omega

theorem not_av_two_Y {m : ℕ} (hm : 4 ≤ m) :
    (2 :: 1 :: (3 :: 1 :: (List.range' 4 (m - 3) ++ [2])).map (· + 2)) ∉ Av (m + 2) := by
  intro hp
  rw [Av_iff] at hp
  obtain ⟨hperm, hfish, h321, h1423, h3124⟩ := hp
  apply h1423
  have hY := Y_getD m hm
  have g : ∀ t, t < m → (2 :: 1 :: (3 :: 1 :: (List.range' 4 (m - 3) ++ [2])).map (· + 2)).getD (t + 2) 0 =
      (if t = 0 then 3 else if t = 1 then 1 else if t = m - 1 then 2 else t + 2) + 2 := by
    intro t ht; have hlen' : (3 :: 1 :: (List.range' 4 (m - 3) ++ [2])).length = m := Y_len m hm
    rw [cons_two_one_getD _ t (by omega), hY t ht]
  refine mk1423 (i := 1) (j := 2) (k := 3) (t := m + 1) (by omega) (by omega) (by omega) (by simp; omega) ?_ ?_ ?_
  · have a := g 1 (by omega)
    simp only [Nat.reduceEqDiff, ↓reduceIte] at a
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    try simp only [Nat.reduceAdd]
    try rw [a]
    simp only [getD_cons2] at a; try rw [show (1 + 2 : ℕ) = 3 from rfl] at a; rw [a]; omega
  · have a := g 1 (by omega); have b := g (m - 1) (by omega)
    simp only [Nat.reduceEqDiff, ↓reduceIte] at a b
    rw [ite_eq_right (by omega)] at b
    rw [show m - 1 + 2 = m + 1 by omega] at b
    try simp only [Nat.reduceAdd]
    try rw [a, b]
    try rw [a]
    try rw [b]
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)]
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)] at a
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)] at b
    omega
  · have a := g (m - 1) (by omega); have b := g 0 (by omega)
    simp only [Nat.reduceEqDiff, ↓reduceIte] at a b
    rw [ite_eq_right (by omega)] at a
    rw [show m - 1 + 2 = m + 1 by omega] at a
    try simp only [Nat.reduceAdd]
    try rw [a, b]
    try rw [a]
    try rw [b]
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)]
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)] at a
    try rw [ite_eq_right (show ¬ m - 1 = 1 by omega)] at b
    omega

-- Front cases a, 1

/-- Starting with a, 1 where a ≥ 4 forces the permutation (n, 1, 2, …, n-1). -/
theorem case_big_front {n : ℕ} {a : ℕ} {q : List ℕ} (hp : (a :: 1 :: q) ∈ Av n) (ha : 4 ≤ a) :
    a :: 1 :: q = n :: List.range' 1 (n - 1) := by
  rw [Av_iff] at hp
  obtain ⟨hperm, hfish, h321, h1423, h3124⟩ := hp
  obtain ⟨ha2, hn, hvals⟩ := front_ge_two hperm
  have hlen := len_perm_range' hperm
  simp at hlen
  have hnd := perm_nodup hperm
  have han : a ≤ n := ((mem_perm_range' hperm a).mp (by simp)).2
  obtain ⟨t2, ht2, ht2v⟩ := exists_idx ((mem_perm_range' hperm 2).mpr ⟨by omega, by omega⟩ : (2:ℕ) ∈ a :: 1 :: q)
  obtain ⟨t3, ht3, ht3v⟩ := exists_idx ((mem_perm_range' hperm 3).mpr ⟨by omega, by omega⟩ : (3:ℕ) ∈ a :: 1 :: q)
  have ht2' : 2 ≤ t2 := by
    rcases t2 with _ | _ | t2
    · simp at ht2v; omega
    · simp at ht2v
    · omega
  have ht3' : 2 ≤ t3 := by
    rcases t3 with _ | _ | t3
    · simp at ht3v; omega
    · simp at ht3v
    · omega
  have h23 : t2 < t3 := by
    by_contra hc
    have hne : t2 ≠ t3 := by intro h; subst h; omega
    have hc : t3 < t2 := by omega
    apply h321
    refine mk321 (i := 0) (j := t3) (k := t2) (by omega) hc (by omega) ?_ ?_
    · rw [ht2v, ht3v]; omega
    · rw [ht3v]; show 3 < (a :: 1 :: q).getD 0 0; simp; omega
  have han' : a = n := by
    by_contra hne
    have halt : a < n := by omega
    obtain ⟨tn, htn, htnv⟩ := exists_idx ((mem_perm_range' hperm n).mpr ⟨by omega, le_rfl⟩ : n ∈ a :: 1 :: q)
    have htn' : 2 ≤ tn := by
      rcases tn with _ | _ | tn
      · simp at htnv; omega
      · simp at htnv; omega
      · omega
    by_cases hnb : tn < t2
    · apply h1423
      refine mk1423 (i := 1) (j := tn) (k := t2) (t := t3) (by omega) hnb h23 (by omega) ?_ ?_ ?_
      · rw [ht2v]; show (a :: 1 :: q).getD 1 0 < 2; simp
      · rw [ht2v, ht3v]; omega
      · rw [ht3v, htnv]; omega
    · have h2n : t2 < tn := by
        have : tn ≠ t2 := by intro h; subst h; omega
        omega
      apply h3124
      refine mk3124 (i := 0) (j := 1) (k := t2) (t := tn) (by omega) (by omega) h2n htn ?_ ?_ ?_
      · rw [ht2v]; show (a :: 1 :: q).getD 1 0 < 2; simp
      · rw [ht2v]; show 2 < (a :: 1 :: q).getD 0 0; simp; omega
      · rw [htnv]; show (a :: 1 :: q).getD 0 0 < n; simp; omega
  subst han'
  have hL : (a :: 1 :: q).length = a := by omega
  have hincr : ∀ i j, 1 ≤ i → i < j → j < a → (a :: 1 :: q).getD i 0 < (a :: 1 :: q).getD j 0 := by
    intro i j hi hij hj
    by_contra hc
    have hc : (a :: 1 :: q).getD j 0 ≤ (a :: 1 :: q).getD i 0 := by omega
    have hne : (a :: 1 :: q).getD i 0 ≠ (a :: 1 :: q).getD j 0 := fun h => by
      have := getD_inj hnd (by omega) (by omega) h; omega
    apply h321
    refine mk321 (i := 0) (j := i) (k := j) (by omega) hij (by omega) (by omega) ?_
    have hbi := (mem_perm_range' hperm _).mp (getD_mem (show i < (a :: 1 :: q).length by omega))
    have hne1 : (a :: 1 :: q).getD i 0 ≠ a := by
      intro h; have := getD_inj hnd (show i < (a :: 1 :: q).length by omega) (show 0 < (a :: 1 :: q).length by omega) (by simpa using h); omega
    have hne2 : (a :: 1 :: q).getD i 0 ≠ 1 ∨ i = 1 := by
      by_cases h : (a :: 1 :: q).getD i 0 = 1
      · right; have := getD_inj hnd (show i < (a :: 1 :: q).length by omega) (show 1 < (a :: 1 :: q).length by omega) (by simpa using h); exact this
      · left; exact h
    have hbj := (mem_perm_range' hperm _).mp (getD_mem (show j < (a :: 1 :: q).length by omega))
    show (a :: 1 :: q).getD i 0 < (a :: 1 :: q).getD 0 0
    simp only [List.getD_cons_zero]
    omega
  have hbnd : ∀ i, 1 ≤ i → i < a → 1 ≤ (a :: 1 :: q).getD i 0 ∧ (a :: 1 :: q).getD i 0 ≤ a - 1 := by
    intro i hi hia
    have hbi := (mem_perm_range' hperm _).mp (getD_mem (show i < (a :: 1 :: q).length by omega))
    have hne1 : (a :: 1 :: q).getD i 0 ≠ a := by
      intro h; have := getD_inj hnd (show i < (a :: 1 :: q).length by omega) (show 0 < (a :: 1 :: q).length by omega) (by simpa using h); omega
    omega
  -- upper bound: value at i is ≤ i, by looking forward
  have hub : ∀ d i, 1 ≤ i → i + d = a - 1 → (a :: 1 :: q).getD i 0 ≤ i := by
    intro d
    induction d with
    | zero =>
      intro i hi hid
      have := hbnd i hi (by omega)
      omega
    | succ d ih =>
      intro i hi hid
      have h1 := ih (i + 1) (by omega) (by omega)
      have h2 := hincr i (i + 1) hi (by omega) (by omega)
      omega
  have hlb : ∀ i, 1 ≤ i → i < a → i ≤ (a :: 1 :: q).getD i 0 := by
    intro i hi hia
    induction i with
    | zero => omega
    | succ i ih =>
      rcases i with _ | i
      · show 1 ≤ (a :: 1 :: q).getD 1 0; simp
      · have := ih (by omega) (by omega)
        have h2 := hincr (i + 1) (i + 1 + 1) (by omega) (by omega) (by omega)
        show i + 1 + 1 ≤ (a :: 1 :: q).getD (i + 1 + 1) 0
        omega
  apply List.ext_getElem
  · rw [X_len a (by omega)]; omega
  · intro i h1 h2
    have hi : i < a := by rw [X_len a (by omega)] at h2; exact h2
    rw [List.getElem_eq_getD (h := h1) 0, List.getElem_eq_getD (h := h2) 0, X_getD a (by omega) i hi]
    rcases i with _ | i
    · simp
    · rw [ite_eq_right (by omega)]
      have u := hub (a - 1 - (i + 1)) (i + 1) (by omega) (by omega)
      have l := hlb (i + 1) (by omega) (by omega)
      omega

/-- Starting with 3, 1 where n ≥ 4 forces (3, 1, 4, …, n, 2). -/
theorem case_three_front {n : ℕ} {q : List ℕ} (hp : (3 :: 1 :: q) ∈ Av n) (hn4 : 4 ≤ n) :
    3 :: 1 :: q = 3 :: 1 :: (List.range' 4 (n - 3) ++ [2]) := by
  rw [Av_iff] at hp
  obtain ⟨hperm, hfish, h321, h1423, h3124⟩ := hp
  obtain ⟨ha2, hn, hvals⟩ := front_ge_two hperm
  have hL : (3 :: 1 :: q).length = n := by simp; omega
  have hnd := perm_nodup hperm
  obtain ⟨t2, ht2, ht2v⟩ := exists_idx ((mem_perm_range' hperm 2).mpr ⟨by omega, by omega⟩ : (2:ℕ) ∈ 3 :: 1 :: q)
  have ht2' : 2 ≤ t2 := by
    rcases t2 with _ | _ | t2
    · simp at ht2v
    · simp at ht2v
    · omega
  -- 2 is last
  have ht2last : t2 = n - 1 := by
    by_contra hc
    have hlt : t2 + 1 < n := by omega
    have hv := (mem_perm_range' hperm _).mp (getD_mem (show t2 + 1 < (3 :: 1 :: q).length by omega))
    have hne2 : (3 :: 1 :: q).getD (t2 + 1) 0 ≠ 2 := by
      intro h; have := getD_inj hnd (show t2 + 1 < (3 :: 1 :: q).length by omega) ht2 (by omega); omega
    have hne1 : (3 :: 1 :: q).getD (t2 + 1) 0 ≠ 1 := by
      intro h; have := getD_inj hnd (show t2 + 1 < (3 :: 1 :: q).length by omega) (show 1 < (3 :: 1 :: q).length by omega) (by simpa using h); omega
    have hne3 : (3 :: 1 :: q).getD (t2 + 1) 0 ≠ 3 := by
      intro h; have := getD_inj hnd (show t2 + 1 < (3 :: 1 :: q).length by omega) (show 0 < (3 :: 1 :: q).length by omega) (by simpa using h); omega
    apply h3124
    refine mk3124 (i := 0) (j := 1) (k := t2) (t := t2 + 1) (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_
    · rw [ht2v]; show (3 :: 1 :: q).getD 1 0 < 2; simp
    · rw [ht2v]; show 2 < (3 :: 1 :: q).getD 0 0; simp
    · show (3 :: 1 :: q).getD 0 0 < (3 :: 1 :: q).getD (t2 + 1) 0; simp only [List.getD_cons_zero]; omega
  -- middle increasing
  have hincr : ∀ i j, 2 ≤ i → i < j → j < n - 1 → (3 :: 1 :: q).getD i 0 < (3 :: 1 :: q).getD j 0 := by
    intro i j hi hij hj
    by_contra hc
    have hc : (3 :: 1 :: q).getD j 0 ≤ (3 :: 1 :: q).getD i 0 := by omega
    have hne : (3 :: 1 :: q).getD i 0 ≠ (3 :: 1 :: q).getD j 0 := fun h => by
      have := getD_inj hnd (by omega) (by omega) h; omega
    apply h321
    have hL' := hL
    refine mk321 (i := i) (j := j) (k := t2) hij (by omega) (by omega) ?_ (by omega)
    rw [ht2v]
    have hbj := (mem_perm_range' hperm _).mp (getD_mem (show j < (3 :: 1 :: q).length by omega))
    have hne2 : (3 :: 1 :: q).getD j 0 ≠ 2 := by
      intro h; have := getD_inj hnd (show j < (3 :: 1 :: q).length by omega) ht2 (by omega); omega
    have hne1 : (3 :: 1 :: q).getD j 0 ≠ 1 := by
      intro h; have := getD_inj hnd (show j < (3 :: 1 :: q).length by omega) (show 1 < (3 :: 1 :: q).length by omega) (by simpa using h); omega
    omega
  have hbnd : ∀ i, 2 ≤ i → i < n - 1 → 4 ≤ (3 :: 1 :: q).getD i 0 ∧ (3 :: 1 :: q).getD i 0 ≤ n := by
    intro i hi hin
    have hbi := (mem_perm_range' hperm _).mp (getD_mem (show i < (3 :: 1 :: q).length by omega))
    have h1 : (3 :: 1 :: q).getD i 0 ≠ 1 := by
      intro h; have := getD_inj hnd (show i < (3 :: 1 :: q).length by omega) (show 1 < (3 :: 1 :: q).length by omega) (by simpa using h); omega
    have h2 : (3 :: 1 :: q).getD i 0 ≠ 2 := by
      intro h; have := getD_inj hnd (show i < (3 :: 1 :: q).length by omega) ht2 (by omega); omega
    have h3 : (3 :: 1 :: q).getD i 0 ≠ 3 := by
      intro h; have := getD_inj hnd (show i < (3 :: 1 :: q).length by omega) (show 0 < (3 :: 1 :: q).length by omega) (by simpa using h); omega
    omega
  -- value at position i (2 ≤ i ≤ n-2) equals i + 2
  have hub : ∀ d i, 2 ≤ i → i + d = n - 2 → (3 :: 1 :: q).getD i 0 ≤ i + 2 := by
    intro d
    induction d with
    | zero =>
      intro i hi hid
      have := hbnd i hi (by omega)
      omega
    | succ d ih =>
      intro i hi hid
      have h1 := ih (i + 1) (by omega) (by omega)
      have h2 := hincr i (i + 1) hi (by omega) (by omega)
      omega
  have hlb : ∀ i, 2 ≤ i → i < n - 1 → i + 2 ≤ (3 :: 1 :: q).getD i 0 := by
    intro i hi hin
    induction i with
    | zero => omega
    | succ i ih =>
      rcases i with _ | i
      · omega
      · rcases i with _ | i
        · have := hbnd 2 (by omega) (by omega)
          show 2 + 2 ≤ (3 :: 1 :: q).getD (0 + 1 + 1) 0
          simp only [Nat.reduceAdd] at this ⊢; omega
        · have := ih (by omega) (by omega)
          have h2 := hincr (i + 1 + 1) (i + 1 + 1 + 1) (by omega) (by omega) (by omega)
          omega
  apply List.ext_getElem
  · rw [Y_len n hn4]; omega
  · intro i h1 h2
    have hi : i < n := by omega
    rw [List.getElem_eq_getD (h := h1) 0, List.getElem_eq_getD (h := h2) 0, Y_getD n hn4 i hi]
    rcases i with _ | (_ | i)
    · simp
    · simp
    · by_cases hl : i + 1 + 1 = n - 1
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hl]
        have e : (3 :: 1 :: q).getD (i + 1 + 1) 0 = 2 := by rw [hl, ← ht2last]; exact ht2v
        exact e
      · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hl]
        have u := hub (n - 2 - (i + 1 + 1)) (i + 1 + 1) (by omega) (by omega)
        have l := hlb (i + 1 + 1) (by omega) (by omega)
        omega

-- Structural characterization

/-- The avoiders are regular, or one of the two exceptional permutations. -/
def IsChar (n : ℕ) (p : List ℕ) : Prop :=
  IsReg p ∨ p = n :: List.range' 1 (n - 1) ∨ (4 ≤ n ∧ p = 3 :: 1 :: (List.range' 4 (n - 3) ++ [2]))

theorem list_three {p : List ℕ} (hp : p.Perm (List.range' 1 3)) :
    p = [1, 2, 3] ∨ p = [1, 3, 2] ∨ p = [2, 1, 3] ∨ p = [2, 3, 1] ∨ p = [3, 1, 2] ∨ p = [3, 2, 1] := by
  have hlen := len_perm_range' hp
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c, p = [a, b, c] := by
    match p, hlen with
    | [a, b, c], _ => exact ⟨a, b, c, rfl⟩
  have ha := (mem_perm_range' hp a).mp (by simp)
  have hb := (mem_perm_range' hp b).mp (by simp)
  have hc := (mem_perm_range' hp c).mp (by simp)
  have hnd := perm_nodup hp
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true,
    not_or] at hnd
  have hsa : a = 1 ∨ a = 2 ∨ a = 3 := by omega
  have hsb : b = 1 ∨ b = 2 ∨ b = 3 := by omega
  have hsc : c = 1 ∨ c = 2 ∨ c = 3 := by omega
  rcases hsa with rfl | rfl | rfl <;> rcases hsb with rfl | rfl | rfl <;> rcases hsc with rfl | rfl | rfl <;>
    simp_all

theorem dropHead_shape {n : ℕ} (hn : 1 ≤ n) {q : List ℕ} (hp : (1 :: q).Perm (List.range' 1 n)) :
    1 :: (dropHead (1 :: q)).map (· + 1) = 1 :: q := by
  have hnd := perm_nodup hp
  have hq2 : ∀ x ∈ q, 2 ≤ x := by
    intro x hx
    have h1 := (tail_vals hp x hx).1
    have := head_ne_of_mem_tail hnd x hx
    omega
  rw [(dropHead_eq q hq2).2]

theorem dropTwo_shape {n : ℕ} (hn : 2 ≤ n) {q : List ℕ} (hp : (2 :: 1 :: q).Perm (List.range' 1 n)) :
    2 :: 1 :: (dropTwo (2 :: 1 :: q)).map (· + 2) = 2 :: 1 :: q := by
  have hnd := perm_nodup hp
  have hq3 : ∀ x ∈ q, 3 ≤ x := by
    intro x hx
    have h1 := (mem_perm_range' hp x).mp (by simp [hx])
    have h2 : x ≠ 2 := head_ne_of_mem_tail hnd x (by simp [hx])
    have h1' : x ≠ 1 := by
      intro h; subst h
      exact (List.nodup_cons.mp (List.nodup_cons.mp hnd).2).1 hx
    omega
  rw [dropTwo_eq q hq3]

theorem char_all : ∀ n : ℕ, 3 ≤ n → ∀ p ∈ Av n, IsChar n p := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn p hp
    have hperm := (Av_iff.mp hp).1
    have hlen := len_perm_range' hperm
    rcases Nat.lt_or_ge n 4 with hlt | hge
    · -- n = 3
      have hn3 : n = 3 := by omega
      subst hn3
      rcases list_three hperm with rfl | rfl | rfl | rfl | rfl | rfl
      · left; intro i hi; simp at hi; interval_cases i <;> simp
      · left; intro i hi; simp at hi; interval_cases i <;> simp
      · left; intro i hi; simp at hi; interval_cases i <;> simp
      · exfalso
        have := (Av_iff.mp hp).2.1
        exact this 0 2 (by omega) (by simp) ⟨by simp, by simp⟩
      · right; left; rfl
      · exfalso
        have := (Av_iff.mp hp).2.2.1
        exact this (mk321 (i := 0) (j := 1) (k := 2) (by omega) (by omega) (by simp) (by simp) (by simp))
    · have h1 := one_near_front (show 1 ≤ n by omega) hp
      rcases p with _ | ⟨a, q⟩
      · simp at hlen; omega
      cases q with
      | nil => simp at hlen; omega
      | cons b q =>
        simp only [List.getD_cons_zero, List.getD_cons_succ] at h1
        rcases h1 with h1 | h1
        · -- starts with 1
          subst h1
          have hav := dropHead_av (show 1 ≤ n by omega) hp
          have hshape := dropHead_shape (show 1 ≤ n by omega) hperm
          have hih := ih (n - 1) (by omega) (by omega) _ hav
          rw [← hshape]
          rcases hih with hreg | hX | ⟨_, hY⟩
          · left
            have hp' := (Av_iff.mp hav).1
            exact reg_cons_one hp' hreg
          · exfalso
            have := not_av_one_X (m := n - 1) (by omega)
            rw [← hX] at this
            have e : n - 1 + 1 = n := by omega
            rw [e] at this
            rw [hshape] at this
            exact this hp
          · exfalso
            have := not_av_one_Y (m := n - 1) (by omega)
            rw [← hY] at this
            have e : n - 1 + 1 = n := by omega
            rw [e] at this
            rw [hshape] at this
            exact this hp
        · -- second entry is 1
          subst h1
          obtain ⟨ha2, _, _⟩ := front_ge_two hperm
          rcases Nat.lt_or_ge a 3 with ha | ha
          · -- a = 2
            have hae : a = 2 := by omega
            subst hae
            have hav := dropTwo_av (show 2 ≤ n by omega) hp
            have hshape := dropTwo_shape (show 2 ≤ n by omega) hperm
            rw [← hshape]
            by_cases hn5 : 5 ≤ n
            · have hih := ih (n - 2) (by omega) (by omega) _ hav
              rcases hih with hreg | hX | ⟨_, hY⟩
              · left
                exact reg_cons_two_one (Av_iff.mp hav).1 hreg
              · exfalso
                have := not_av_two_X (m := n - 2) (by omega)
                rw [← hX] at this
                have e : n - 2 + 2 = n := by omega
                rw [e] at this
                rw [hshape] at this
                exact this hp
              · exfalso
                have := not_av_two_Y (m := n - 2) (by omega)
                rw [← hY] at this
                have e : n - 2 + 2 = n := by omega
                rw [e] at this
                rw [hshape] at this
                exact this hp
            · -- n = 4
              have hn4 : n = 4 := by omega
              subst hn4
              have hpm := (Av_iff.mp hav).1
              have hl2 := len_perm_range' hpm
              have hlen2 : (dropTwo (2 :: 1 :: q)).length = 2 := by omega
              obtain ⟨x, y, hxy⟩ : ∃ x y, dropTwo (2 :: 1 :: q) = [x, y] := by
                match hh : dropTwo (2 :: 1 :: q), hlen2 with
                | [x, y], _ => exact ⟨x, y, rfl⟩
              have hx := (mem_perm_range' hpm x).mp (by rw [hxy]; simp)
              have hy := (mem_perm_range' hpm y).mp (by rw [hxy]; simp)
              have hnd2 := perm_nodup hpm
              rw [hxy] at hnd2
              simp at hnd2
              left
              rw [hxy]
              have : (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1) := by omega
              rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> (intro i hi; simp at hi; interval_cases i <;> simp)
          · rcases Nat.lt_or_ge a 4 with ha' | ha'
            · have hae : a = 3 := by omega
              subst hae
              right; right
              exact ⟨hge, case_three_front hp hge⟩
            · right; left
              exact case_big_front hp ha'

-- Counting

def X (n : ℕ) : List ℕ := n :: List.range' 1 (n - 1)
def Y (n : ℕ) : List ℕ := 3 :: 1 :: (List.range' 4 (n - 3) ++ [2])
def Regs (n : ℕ) : Set (List ℕ) := {p | p.Perm (List.range' 1 n) ∧ IsReg p}

theorem reg_head {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 n)) (hr : IsReg p) (hn : 1 ≤ n) :
    p.getD 0 0 = 1 ∨ p.getD 0 0 = 2 := by
  have hl := len_perm_range' hp
  rcases hr 0 (by omega) with h | ⟨_, h, _⟩ | ⟨h, _, _⟩ <;> omega

theorem not_reg_X {n : ℕ} (hn : 3 ≤ n) : ¬ IsReg (X n) := by
  intro hr
  have := reg_head (X_perm n (by omega)) hr (by omega)
  have hx : (X n).getD 0 0 = n := rfl
  rcases this with h | h <;> (simp only [X, List.getD_cons_zero] at h; omega)

theorem not_reg_Y {n : ℕ} (hn : 4 ≤ n) : ¬ IsReg (Y n) := by
  intro hr
  have := reg_head (Y_perm n hn) hr (by omega)
  have hx : (Y n).getD 0 0 = 3 := rfl
  rcases this with h | h <;> (simp only [Y, List.getD_cons_zero] at h; omega)

theorem X_ne_Y {n : ℕ} (hn : 4 ≤ n) : X n ≠ Y n := by
  intro h
  have hx : (X n).getD 0 0 = n := rfl
  have hy : (Y n).getD 0 0 = 3 := rfl
  rw [h, hy] at hx
  -- n could be 3, excluded
  by_cases h3 : n = 3
  · omega
  · -- n ≥ 4
    omega

theorem Av_eq {n : ℕ} (hn : 4 ≤ n) : Av n = Regs n ∪ {X n, Y n} := by
  ext p
  constructor
  · intro hp
    rcases char_all n (by omega) p hp with h | h | ⟨_, h⟩
    · left; exact ⟨(Av_iff.mp hp).1, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Set.mem_insert_of_mem _ (Set.mem_singleton_iff.mpr h))
  · intro hp
    rcases hp with hp | hp
    · exact reg_av hp.1 hp.2
    · have h := hp
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases h with rfl | rfl
      · exact X_av (by omega)
      · exact Y_av hn

theorem Av_ncard {n : ℕ} (hn : 4 ≤ n) : (Av n).ncard = (Regs n).ncard + 2 := by
  rw [Av_eq hn]
  have hX : X n ∉ Regs n := fun h => not_reg_X (by omega) h.2
  have hY : Y n ∉ Regs n := fun h => not_reg_Y hn h.2
  have hXY : X n ≠ Y n := X_ne_Y hn
  have hdisj : Disjoint (Regs n) {X n, Y n} := by
    rw [Set.disjoint_left]
    intro p hp hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
    rcases hq with rfl | rfl
    · exact hX hp
    · exact hY hp
  have f1 : (Regs n).Finite :=
    Set.Finite.subset (List.finite_toSet (List.permutations (List.range' 1 n)))
      (fun p hp => List.mem_permutations.mpr hp.1)
  have f2 : ({X n, Y n} : Set (List ℕ)).Finite := (Set.finite_singleton _).insert _
  rw [Set.ncard_union_eq hdisj f1 f2]
  rw [Set.ncard_pair hXY]

-- decomposition of regular permutations by the last entry
theorem reg_last {p : List ℕ} (hr : IsReg p) (hl : 1 ≤ p.length) :
    p.getD (p.length - 1) 0 = p.length ∨
      (2 ≤ p.length ∧ p.getD (p.length - 1) 0 = p.length - 1 ∧ p.getD (p.length - 2) 0 = p.length) := by
  have hi : p.length - 1 < p.length := by omega
  rcases hr _ hi with h | ⟨h, _, _⟩ | ⟨_, h, h2⟩
  · left; omega
  · omega
  · right
    rw [show p.length - 1 - 1 = p.length - 2 by omega] at h2
    exact ⟨by omega, by omega, by omega⟩

theorem getD_append_left {l₁ l₂ : List ℕ} {i : ℕ} (hi : i < l₁.length) :
    (l₁ ++ l₂).getD i 0 = l₁.getD i 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getElem_append_left hi,
    List.getD_eq_getElem _ _ hi]

theorem getD_append_right {l₁ l₂ : List ℕ} {i : ℕ} (hi : l₁.length ≤ i) (hi2 : i < l₁.length + l₂.length) :
    (l₁ ++ l₂).getD i 0 = l₂.getD (i - l₁.length) 0 := by
  rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega), List.getElem_append_right hi,
    List.getD_eq_getElem _ _ (by omega)]

/-- Remove the last entry. -/
theorem dropLast_reg {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 (n + 1))) (hr : IsReg p)
    (hlast : p.getD n 0 = n + 1) : p.dropLast.Perm (List.range' 1 n) ∧ IsReg p.dropLast := by
  have hl := len_perm_range' hp
  have hsplit : p = p.dropLast ++ [n + 1] := by
    have hne : p ≠ [] := by intro h; simp [h] at hl
    have h1 := List.dropLast_append_getLast hne
    rw [List.getLast_eq_getElem] at h1
    have hidx : p.length - 1 = n := by omega
    have h2 : p.getLast hne = n + 1 := by
      rw [List.getLast_eq_getElem, ← hlast, List.getD_eq_getElem _ _ (by omega)]
      congr 1
    conv_lhs => rw [← h1]
    rw [show p[p.length - 1] = n + 1 by rw [← h2, List.getLast_eq_getElem]]
  have hdl : p.dropLast.length = n := by simp [hl]
  have hg : ∀ i, i < n → p.dropLast.getD i 0 = p.getD i 0 := by
    intro i hi
    conv_rhs => rw [hsplit]
    rw [getD_append_left (by omega)]
  constructor
  · apply perm_range'_of
    · exact (List.dropLast_sublist p).nodup (perm_nodup hp)
    · exact hdl
    · intro x hx
      have hxp : x ∈ p := (List.dropLast_sublist p).subset hx
      have := (mem_perm_range' hp x).mp hxp
      refine ⟨this.1, ?_⟩
      by_contra hc
      have hxn : x = n + 1 := by omega
      subst hxn
      -- n+1 occurs only at the last position
      obtain ⟨t, ht, htv⟩ := exists_idx hxp
      have htn : t = n := getD_inj (perm_nodup hp) (by omega) (by omega) (by rw [htv, hlast])
      -- dropLast doesn't contain index n
      obtain ⟨s, hs, hsv⟩ := exists_idx hx
      have hs' : s < n := by omega
      have : p.dropLast.getD s 0 = p.getD s 0 := hg s hs'
      rw [hsv] at this
      have := getD_inj (perm_nodup hp) (show s < p.length by omega) (show t < p.length by omega)
        (by rw [← this, htv])
      omega
  · intro i hi
    rw [hdl] at hi
    have hgi := hg i hi
    rcases hr i (by omega) with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left; rw [hgi]; exact h
    · by_cases hin : i + 1 < n
      · right; left
        refine ⟨by omega, by rw [hgi]; exact h2, ?_⟩
        rw [hg (i+1) hin]; exact h3
      · -- position i is n-1, value n+1? h2 says p_i = i+2 = n+1, but n+1 is last
        exfalso
        have : p.getD i 0 = n + 1 := by omega
        have := getD_inj (perm_nodup hp) (show i < p.length by omega) (show n < p.length by omega)
          (by rw [this, hlast])
        omega
    · right; right
      refine ⟨h1, by rw [hgi]; exact h2, ?_⟩
      rw [hg (i-1) (by omega)]; exact h3

theorem dropLast2_reg {n : ℕ} {p : List ℕ} (hp : p.Perm (List.range' 1 (n + 2))) (hr : IsReg p)
    (hlast : p.getD (n + 1) 0 = n + 1) (hprev : p.getD n 0 = n + 2) :
    (p.dropLast.dropLast).Perm (List.range' 1 n) ∧ IsReg (p.dropLast.dropLast) := by
  have hl := len_perm_range' hp
  set d := p.dropLast.dropLast with hd
  have hdl : d.length = n := by simp [hd, hl]
  have hsub : d.Sublist p := (List.dropLast_sublist _).trans (List.dropLast_sublist _)
  have hg : ∀ i, i < n → d.getD i 0 = p.getD i 0 := by
    intro i hi
    simp only [hd, List.dropLast_eq_take, List.getD_eq_getElem?_getD, List.getElem?_take]
    rw [ite_eq_left (by simp [hl]; omega), ite_eq_left (by omega)]
  constructor
  · apply perm_range'_of
    · exact hsub.nodup (perm_nodup hp)
    · exact hdl
    · intro x hx
      have hxp : x ∈ p := hsub.subset hx
      have := (mem_perm_range' hp x).mp hxp
      refine ⟨this.1, ?_⟩
      by_contra hc
      obtain ⟨s, hs, hsv⟩ := exists_idx hx
      have hs' : s < n := by omega
      rw [hg s hs'] at hsv
      obtain ⟨t, ht, htv⟩ := exists_idx hxp
      have : s = t := getD_inj (perm_nodup hp) (by omega) ht (by rw [hsv, htv])
      -- x is n+1 or n+2, located at n or n+1
      have hloc : t = n ∨ t = n + 1 := by
        by_cases hx1 : x = n + 1
        · right
          exact getD_inj (perm_nodup hp) ht (by omega) (by rw [htv, hx1]; exact hlast.symm)
        · left
          have hx2 : x = n + 2 := by omega
          exact getD_inj (perm_nodup hp) ht (by omega) (by rw [htv, hx2]; exact hprev.symm)
      omega
  · intro i hi
    rw [hdl] at hi
    have hgi := hg i hi
    rcases hr i (by omega) with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · left; rw [hgi]; exact h
    · by_cases hin : i + 1 < n
      · right; left
        refine ⟨by omega, by rw [hgi]; exact h2, ?_⟩
        rw [hg (i+1) hin]; exact h3
      · exfalso
        -- p_i = i+2 = n+1 = hlast value, position i = n-1 ≠ n+1
        have : p.getD i 0 = n + 1 := by omega
        have := getD_inj (perm_nodup hp) (show i < p.length by omega) (show n + 1 < p.length by omega)
          (by rw [this, hlast])
        omega
    · right; right
      refine ⟨h1, by rw [hgi]; exact h2, ?_⟩
      rw [hg (i-1) (by omega)]; exact h3

theorem append_last_reg {n : ℕ} {r : List ℕ} (hp : r.Perm (List.range' 1 n)) (hr : IsReg r) :
    (r ++ [n + 1]).Perm (List.range' 1 (n + 1)) ∧ IsReg (r ++ [n + 1]) := by
  have hl := len_perm_range' hp
  constructor
  · have h : List.range' 1 (n + 1) = List.range' 1 n ++ [n + 1] := by
      rw [range'_concat']; congr 2; omega
    rw [h]
    exact hp.append_right _
  · intro i hi
    simp only [List.length_append, List.length_singleton, hl] at hi
    by_cases hin : i < n
    · rw [getD_append_left (by omega)]
      rcases hr i (by omega) with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left; exact h
      · right; left
        refine ⟨by simp [hl]; omega, h2, ?_⟩
        by_cases hin2 : i + 1 < n
        · rw [getD_append_left (by omega)]; exact h3
        · -- i+1 = n, r.getD (i+1) would be... h1 says i+1 < r.length = n. contradiction
          omega
      · right; right
        refine ⟨h1, h2, ?_⟩
        rw [getD_append_left (by omega)]; exact h3
    · have : i = n := by omega
      subst this
      left
      rw [getD_append_right (by omega) (by simp [hl])]
      simp [hl]

theorem append_swap_reg {n : ℕ} {r : List ℕ} (hp : r.Perm (List.range' 1 n)) (hr : IsReg r) :
    (r ++ [n + 2, n + 1]).Perm (List.range' 1 (n + 2)) ∧ IsReg (r ++ [n + 2, n + 1]) := by
  have hl := len_perm_range' hp
  constructor
  · have h : List.range' 1 (n + 2) = List.range' 1 n ++ [n + 1, n + 2] := by
      apply List.ext_getElem
      · simp
      · intro i h1 h2
        have hi : i < n + 2 := by simpa using h1
        rw [← List.getD_eq_getElem _ _ h1, ← List.getD_eq_getElem _ _ h2, range'_getD hi]
        by_cases hin : i < n
        · rw [getD_append_left (by simpa using hin), range'_getD hin]
        · rw [getD_append_right (by simpa using hin) (by simpa using hi)]
          simp only [List.length_range']
          by_cases hi2 : i = n
          · rw [hi2, Nat.sub_self]; simp; omega
          · have : i - n = 1 := by omega
            rw [this]; simp; omega
    rw [h]
    refine hp.append ?_
    exact List.Perm.swap _ _ _
  · intro i hi
    simp only [List.length_append, List.length_cons, List.length_nil, hl] at hi
    by_cases hin : i < n
    · rw [getD_append_left (by omega)]
      rcases hr i (by omega) with h | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · left; exact h
      · right; left
        refine ⟨by simp [hl]; omega, h2, ?_⟩
        by_cases hin2 : i + 1 < n
        · rw [getD_append_left (by omega)]; exact h3
        · omega
      · right; right
        refine ⟨h1, h2, ?_⟩
        rw [getD_append_left (by omega)]; exact h3
    · by_cases hi2 : i = n
      · subst hi2
        right; left
        refine ⟨by simp [hl], ?_, ?_⟩
        · rw [getD_append_right (by omega) (by simp [hl])]; simp [hl]
        · rw [getD_append_right (by omega) (by simp [hl])]; simp [hl]
      · have : i = n + 1 := by omega
        subst this
        right; right
        refine ⟨by omega, ?_, ?_⟩
        · rw [getD_append_right (by omega) (by simp [hl])]; simp [hl]
        · rw [show n + 1 - 1 = n by omega, getD_append_right (by omega) (by simp [hl])]
          simp [hl]

theorem dropLast_dropLast_eq {n : ℕ} {p : List ℕ} (hl : p.length = n + 2)
    (hlast : p.getD (n + 1) 0 = n + 1) (hprev : p.getD n 0 = n + 2) :
    p.dropLast.dropLast ++ [n + 2, n + 1] = p := by
  have hne : p ≠ [] := by intro h; simp [h] at hl
  have h1 := List.dropLast_append_getLast hne
  have hlast' : p.getLast hne = n + 1 := by
    rw [List.getLast_eq_getElem, ← hlast, List.getD_eq_getElem _ _ (by omega)]
    congr 1; omega
  have hdl : p.dropLast.length = n + 1 := by simp [hl]
  have hne2 : p.dropLast ≠ [] := by intro h; rw [h] at hdl; simp at hdl
  have h2 := List.dropLast_append_getLast hne2
  have hprev' : p.dropLast.getLast hne2 = n + 2 := by
    have e : p.dropLast.getD n 0 = p.getD n 0 := by
      rw [List.dropLast_eq_take, List.getD_eq_getElem?_getD, List.getElem?_take, ite_eq_left (by omega)]
      rfl
    rw [List.getLast_eq_getElem, ← hprev, ← e, List.getD_eq_getElem _ _ (by omega)]
    congr 1; omega
  calc p.dropLast.dropLast ++ [n + 2, n + 1]
      = (p.dropLast.dropLast ++ [n + 2]) ++ [n + 1] := by simp
    _ = (p.dropLast.dropLast ++ [p.dropLast.getLast hne2]) ++ [n + 1] := by rw [hprev']
    _ = p.dropLast ++ [n + 1] := by rw [h2]
    _ = p.dropLast ++ [p.getLast hne] := by rw [hlast']
    _ = p := h1

theorem dropLast_eq_append {n : ℕ} {p : List ℕ} (hl : p.length = n + 1) (hlast : p.getD n 0 = n + 1) :
    p.dropLast ++ [n + 1] = p := by
  have hne : p ≠ [] := by intro h; simp [h] at hl
  have h1 := List.dropLast_append_getLast hne
  have hlast' : p.getLast hne = n + 1 := by
    rw [List.getLast_eq_getElem, ← hlast, List.getD_eq_getElem _ _ (by omega)]
    congr 1; omega
  conv_rhs => rw [← h1]
  rw [hlast']

theorem regs_count : ∀ n : ℕ, (Regs n).ncard = Nat.fib (n + 1) := by
  -- strong induction with two steps
  have key : ∀ n : ℕ, (Regs (n + 2)).ncard = (Regs (n + 1)).ncard + (Regs n).ncard := by
    intro n
    -- bijection
    let A : Set (List ℕ) := (fun r => r ++ [n + 2]) '' Regs (n + 1)
    let B : Set (List ℕ) := (fun r => r ++ [n + 2, n + 1]) '' Regs n
    have hA : A ⊆ Regs (n + 2) := by
      rintro p ⟨r, hr, rfl⟩
      exact append_last_reg (n := n + 1) hr.1 hr.2
    have hB : B ⊆ Regs (n + 2) := by
      rintro p ⟨r, hr, rfl⟩
      exact append_swap_reg hr.1 hr.2
    have hcover : Regs (n + 2) ⊆ A ∪ B := by
      intro p hp
      have hl := len_perm_range' hp.1
      rcases reg_last hp.2 (by omega) with h | ⟨_, h, h2⟩
      · left
        refine ⟨p.dropLast, ?_, ?_⟩
        · have hl' : p.getD (n + 1) 0 = n + 2 := by rw [show n + 1 = p.length - 1 by omega]; omega
          exact dropLast_reg (n := n + 1) hp.1 hp.2 hl'
        · have hl' : p.getD (n + 1) 0 = n + 2 := by rw [show n + 1 = p.length - 1 by omega]; omega
          exact dropLast_eq_append (n := n + 1) (by omega) hl'
      · right
        have hl1 : p.getD (n + 1) 0 = n + 1 := by rw [show n + 1 = p.length - 1 by omega]; omega
        have hl2 : p.getD n 0 = n + 2 := by rw [show n = p.length - 2 by omega]; omega
        refine ⟨p.dropLast.dropLast, dropLast2_reg hp.1 hp.2 hl1 hl2, ?_⟩
        exact dropLast_dropLast_eq (by omega) hl1 hl2
    have hdisj : Disjoint A B := by
      rw [Set.disjoint_left]
      rintro p ⟨r, hr, rfl⟩ ⟨s, hs, hs'⟩
      have hlr := len_perm_range' hr.1
      have e : (r ++ [n + 2]).getD (n + 1) 0 = n + 2 := by
        rw [getD_append_right (by omega) (by simp [hlr])]; simp [hlr]
      have e2 : (s ++ [n + 2, n + 1]).getD (n + 1) 0 = n + 1 := by
        have hls := len_perm_range' hs.1
        rw [getD_append_right (by omega) (by simp [hls])]; simp [hls]
      dsimp only at hs'
      rw [hs'] at e2
      omega
    have hcA : A.ncard = (Regs (n + 1)).ncard := by
      apply Set.ncard_image_of_injective
      intro a b hab
      exact List.append_cancel_right hab
    have hcB : B.ncard = (Regs n).ncard := by
      apply Set.ncard_image_of_injective
      intro a b hab
      exact List.append_cancel_right hab
    have hunion : Regs (n + 2) = A ∪ B := Set.Subset.antisymm hcover (Set.union_subset hA hB)
    have fA : A.Finite := Set.Finite.subset
      (Set.Finite.subset (List.finite_toSet (List.permutations (List.range' 1 (n + 2))))
        (fun p hp => List.mem_permutations.mpr hp.1)) hA
    have fB : B.Finite := Set.Finite.subset
      (Set.Finite.subset (List.finite_toSet (List.permutations (List.range' 1 (n + 2))))
        (fun p hp => List.mem_permutations.mpr hp.1)) hB
    rw [hunion, Set.ncard_union_eq hdisj fA fB, hcA, hcB]
  have h0 : (Regs 0).ncard = 1 := by
    have : Regs 0 = {[]} := by
      ext p
      simp only [Regs, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h
        have := len_perm_range' h.1
        exact List.eq_nil_of_length_eq_zero (by simpa using this)
      · intro h; subst h
        refine ⟨by simp, ?_⟩
        intro i hi; simp at hi
    rw [this, Set.ncard_singleton]
  have h1 : (Regs 1).ncard = 1 := by
    have : Regs 1 = {[1]} := by
      ext p
      simp only [Regs, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · intro h
        have hl := len_perm_range' h.1
        obtain ⟨a, rfl⟩ : ∃ a, p = [a] := by
          match p, hl with
          | [a], _ => exact ⟨a, rfl⟩
        have ha := (mem_perm_range' h.1 a).mp (by simp)
        have : a = 1 := by omega
        rw [this]
      · intro h; subst h
        refine ⟨by decide, ?_⟩
        intro i hi; simp at hi; subst hi; left; rfl
    rw [this, Set.ncard_singleton]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [h0]; rfl
    | 1 => rw [h1]; rfl
    | m + 2 =>
      rw [key m, ih (m + 1) (by omega), ih m (by omega)]
      rw [show m + 2 + 1 = (m + 1) + 1 + 1 by omega, Nat.fib_add_two]
      have f1 : Nat.fib (m + 1 + 1) = Nat.fib (m + 1) + Nat.fib m := by
        rw [Nat.fib_add_two]; omega
      have f2 : Nat.fib (m + 1 + 1 + 1) = Nat.fib (m + 1 + 1) + Nat.fib (m + 1) := by
        rw [show m + 1 + 1 + 1 = (m + 1) + 2 by omega, Nat.fib_add_two]; omega
      have f3 : Nat.fib (m + 1 + 1) = Nat.fib (m + 2) := rfl
      omega

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  show (Av n).ncard = Nat.fib (n + 1) + 2
  rw [Av_ncard hn, regs_count]
