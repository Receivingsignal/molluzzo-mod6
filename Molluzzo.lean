import Init

/-!
Strongly balanced Steinhaus triangles modulo six.
No dependencies beyond Lean's Init. Indices start at zero.
The proof separates finite words, counting, periodicity and certificate checks.
-/

namespace Molluzzo

abbrev Digit := Fin 6
abbrev Word (n : Nat) := Fin n → Digit
abbrev Row := Nat → Digit
abbrev Grid := Nat → Nat → Digit

/-- The entry on the first row is x j. Fin 6 addition is positive addition modulo 6. -/
def cell (x : Row) : Grid
  | 0, j => x j
  | i+1, j => cell x i j + cell x i (j+1)

theorem positive_sum (x : Row) (i j : Nat) :
    (cell x (i+1) j).val = ((cell x i j).val + (cell x i (j+1)).val) % 6 := by
  rw [cell]
  rfl

def takeWord (x : Row) (n : Nat) : Word n := fun j => x j.val

def extend {n : Nat} (w : Word n) : Row :=
  fun j => if h : j < n then w ⟨j,h⟩ else 0

def shorten {n : Nat} (w : Word n) {m : Nat} (h : m ≤ n) : Word m :=
  fun j => w ⟨j.val, Nat.lt_of_lt_of_le j.isLt h⟩

/-- Sum of f at 0,...,n-1. -/
def tot : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => tot n f + f n

def diag (f : Nat → Nat → Nat) (s : Nat) : Nat :=
  tot (s+1) fun i => f i (s-i)

def triangle (f : Nat → Nat → Nat) (n : Nat) : Nat := tot n (diag f)

def hit (g : Grid) (d : Digit) (i j : Nat) : Nat := if g i j = d then 1 else 0

/-- Sum of the indicator i+j<n, enumerating s=i+j and then i=0,...,s. -/
def occurrences {n : Nat} (w : Word n) (d : Digit) : Nat :=
  triangle (hit (cell (extend w)) d) n

def Balanced {n : Nat} (w : Word n) : Prop :=
  ∀ d : Digit, 12 * occurrences w d = n * (n+1)

/-- One fixed word, every prefix of length n−12t, including length zero. -/
def StronglyBalanced {n : Nat} (w : Word n) : Prop :=
  ∀ t : Nat, 12 * t ≤ n → Balanced (shorten w (Nat.sub_le n (12*t)))

theorem tot_congr {n : Nat} {f g : Nat → Nat} (h : ∀ i, i < n → f i = g i) :
    tot n f = tot n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tot, tot, ih (fun i hi => h i (by omega)), h n (by omega)]

/-- A retained cell of a finite triangle is independent of any padding. -/
theorem local_cell {x y : Row} {n : Nat} (h : ∀ j, j < n → x j = y j)
    (i j : Nat) (hij : i+j < n) : cell x i j = cell y i j := by
  induction i generalizing j with
  | zero => simpa [cell] using h j (by omega)
  | succ i ih =>
    rw [cell, cell, ih j (by omega), ih (j+1) (by omega)]

theorem occurrences_take (x : Row) (n : Nat) (d : Digit) :
    occurrences (takeWord x n) d = triangle (hit (cell x) d) n := by
  have hx : ∀ j, j < n → extend (takeWord x n) j = x j := by
    intro j h
    simp [extend, takeWord, h]
  unfold occurrences triangle
  apply tot_congr
  intro s hs
  unfold diag
  apply tot_congr
  intro i hi
  unfold hit
  rw [local_cell hx i (s-i) (by omega)]

theorem tot_split (m n : Nat) (f : Nat → Nat) :
    tot (m+n) f = tot m f + tot n (fun i => f (m+i)) := by
  induction n with
  | zero => simp [tot]
  | succ n ih =>
    rw [Nat.add_succ, tot, ih]
    simp only [tot, Nat.add_assoc]

theorem tot_plus (n : Nat) (f g : Nat → Nat) :
    tot n (fun i => f i + g i) = tot n f + tot n g := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [tot, ih]; omega

theorem tot_zero (n : Nat) : tot n (fun _ => 0) = 0 := by
  induction n <;> simp_all [tot]

theorem tot_swap (m n : Nat) (f : Nat → Nat → Nat) :
    tot m (fun i => tot n (f i)) = tot n (fun j => tot m (fun i => f i j)) := by
  induction m with
  | zero => simp [tot, tot_zero]
  | succ m ih =>
    simp only [tot, ih, tot_plus]

def Periodic (f : Nat → Nat → Nat) : Prop :=
  (∀ i j, 4 ≤ j → f i (j+12) = f i j) ∧
  (∀ i j, 4 ≤ i → f (i+12) j = f i j)

def square (f : Nat → Nat → Nat) : Nat :=
  tot 12 (fun i => tot 12 (fun j => f (4+i) (4+j)))

theorem full_period {f : Nat → Nat → Nat} (hp : Periodic f) (i l : Nat) (hl : 4 ≤ l) :
    tot 12 (fun j => f i (l+j)) = tot 12 (fun j => f i (4+j)) := by
  let g := fun j => f i (4+j)
  let t := l-4
  have h0 : tot (t+12) g = tot (12+t) g := by rw [Nat.add_comm t]
  rw [tot_split, tot_split 12] at h0
  have h1 : tot t (fun j => g (12+j)) = tot t g := by
    apply tot_congr
    intro j _
    dsimp [g]
    rw [show 4+(12+j) = 4+j+12 by omega, hp.1 i (4+j) (by omega)]
  rw [h1, Nat.add_comm (tot 12 g)] at h0
  have eq := Nat.add_left_cancel h0
  apply Eq.trans _ eq
  apply tot_congr
  intro j _
  dsimp [g,t]
  rw [show 4+(l-4+j) = l+j by omega]

/-- Cancel the first four and the last s−3 cells of diagonal s+12
    with the whole of diagonal s. -/
theorem diag_step {f : Nat → Nat → Nat} (hp : Periodic f)
    (s : Nat) (hs : 8 ≤ s) :
    diag f (s+12) = diag f s + tot 12 (fun k => f (4+k) (s+12-(4+k))) := by
  let u := fun i => f i (s+12-i)
  let v := fun i => f i (s-i)
  have h1 : tot 4 u = tot 4 v := by
    apply tot_congr
    intro i hi
    dsimp [u,v]
    rw [show s+12-i = s-i+12 by omega, hp.1 i (s-i) (by omega)]
  have h2 : tot (s-3) (fun k => u (4+(12+k))) = tot (s-3) (fun k => v (4+k)) := by
    apply tot_congr
    intro k _
    dsimp [u,v]
    rw [show s+12-(4+(12+k)) = s-(4+k) by omega,
        show 4+(12+k) = 4+k+12 by omega, hp.2 (4+k) _ (by omega)]
  change tot (s+12+1) u = tot (s+1) v + tot 12 (fun k => u (4+k))
  rw [show s+12+1=4+(12+(s-3)) by omega, show s+1=4+(s-3) by omega,
      tot_split 4 _ u, tot_split 12, tot_split 4 _ v, h1, h2]
  omega

theorem triangle_step {f : Nat → Nat → Nat} (hp : Periodic f)
    (n : Nat) (hn : 8 ≤ n) :
    triangle f (n+24) + triangle f n = 2 * triangle f (n+12) + square f := by
  let g := fun t k => f (4+k) (n+t+12-(4+k))
  have h1 : tot 12 (fun t => diag f (n+12+t)) =
      tot 12 (fun t => diag f (n+t)) + tot 12 (fun t => tot 12 (g t)) := by
    rw [← tot_plus]
    apply tot_congr
    intro t _
    rw [show n+12+t=n+t+12 by omega]
    exact diag_step hp (n+t) (by omega)
  have h2 : tot 12 (fun t => tot 12 (g t)) = square f := by
    rw [tot_swap]
    apply tot_congr
    intro k hk
    apply Eq.trans _ (full_period hp (4+k) (n+12-(4+k)) (by omega))
    apply tot_congr
    intro t _
    dsimp [g]
    rw [show n+t+12-(4+k)=n+12-(4+k)+t by omega]
  rw [h2] at h1
  unfold triangle
  rw [show n+24=n+12+12 by omega, tot_split (n+12) 12, tot_split n 12, h1]
  omega

def RightCount (f : Nat → Nat → Nat) (n : Nat) : Prop :=
  12 * triangle f n = n * (n+1)

theorem advance {f : Nat → Nat → Nat} (hp : Periodic f) (hq : square f = 24)
    (n : Nat) (hn : 8 ≤ n) (h0 : RightCount f n) (h1 : RightCount f (n+12)) :
    RightCount f (n+24) := by
  have h2 := triangle_step hp n hn
  rw [hq] at h2
  unfold RightCount at *
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at h0 h1 ⊢
  omega

theorem progression {f : Nat → Nat → Nat} (hp : Periodic f) (hq : square f = 24)
    (b : Nat) (hb : 8 ≤ b) (h0 : RightCount f b) (h1 : RightCount f (b+12))
    (k : Nat) : RightCount f (b+12*k) := by
  suffices h : RightCount f (b+12*k) ∧ RightCount f (b+12*k+12) from h.1
  induction k with
  | zero => exact ⟨h0,h1⟩
  | succ k ih =>
    rw [show b+12*(k+1)=b+12*k+12 by omega]
    exact ⟨ih.2, advance hp hq _ (by omega) ih.1 ih.2⟩

/- A four-digit initial segment followed by a period of twelve.
   Rows are stored in decimal, most significant digit first, padded to length 16. -/
def wrap (j : Nat) : Nat := if j < 4 then j else 4 + (j-4)%12

theorem wrap_lt (j : Nat) : wrap j < 16 := by unfold wrap; split <;> omega
theorem wrap_small (j : Nat) (h : j < 16) : wrap j = j := by
  unfold wrap
  split <;> omega

theorem wrap_period (j : Nat) (h : 4 ≤ j) : wrap (j+12) = wrap j := by
  simp only [wrap]
  split <;> split <;> omega

theorem wrap_next (j : Nat) : wrap (wrap j + 1) = wrap (j+1) := by
  by_cases hj : j < 4
  · rw [wrap_small j (by omega)]
  · rw [show wrap (wrap j+1) = 4+(wrap j+1-4)%12 by
          unfold wrap; split <;> split <;> omega]
    unfold wrap
    split <;> split <;> omega

def digit (r j : Nat) : Digit :=
  ⟨((r / 10^(15-j)) % 10) % 6, Nat.mod_lt _ (by decide)⟩

def chart (T : List Nat) : Grid :=
  fun i j => digit (T.getD (wrap i) 0) (wrap j)

def seed (T : List Nat) : Row := chart T 0

def Test (T : List Nat) : Prop :=
  ∀ i j : Fin 16, chart T (i.val+1) j.val =
    chart T i.val j.val + chart T i.val (j.val+1)

theorem chart_step {T : List Nat} (h : Test T) (i j : Nat) :
    chart T (i+1) j = chart T i j + chart T i (j+1) := by
  have t := h ⟨wrap i, wrap_lt i⟩ ⟨wrap j, wrap_lt j⟩
  simp only [chart, wrap_next, wrap_small _ (wrap_lt _)] at t
  exact t

theorem chart_eq {T : List Nat} (h : Test T) : cell (seed T) = chart T := by
  funext i j
  induction i generalizing j with
  | zero => rfl
  | succ i ih =>
    rw [cell, ih j, ih (j+1), chart_step h]

theorem chart_period (T : List Nat) (d : Digit) : Periodic (hit (chart T) d) := by
  constructor
  · intro i j hj; simp only [hit, chart, wrap_period j hj]
  · intro i j hi; simp only [hit, chart, wrap_period i hi]

set_option maxRecDepth 16000
set_option maxHeartbeats 8000000

-- 2113(355410) repeated from the first parenthesis.
def A : List Nat :=
  [2113355410355410, 3240243513243513, 5042012045012045, 5402132435132435,
   3423450120450120, 1051351324351324, 1504204501204501, 0540243513243513,
   5342012045012045, 2102132435132435, 3123450120450120, 4351351324351324,
   1204204501204501, 3240243513243513, 5042012045012045, 5402132435132435]

-- (432402105402) repeated from the first parenthesis.
def B : List Nat :=
  [4324021054024324, 1504231534201504, 0540540210210540, 5345342312315345,
   2132105435402132, 3453153123423453, 1324024351051324, 4504201201504504,
   3540213210543540, 2342345315312342, 5105132402435105, 0150450420120150,
   1054354021321054, 1531234234531531, 0243510513240243, 2012015045042012]

-- 0412(155442152445) repeated from the first parenthesis.
def C : List Nat :=
  [0412155442152445, 4533043203010230, 3203415233112530, 5231501504231234,
   1540510540543513, 0345015345312042, 3135102132432402, 4420123450150423,
   2021351351054054, 2234204201534531, 4510240210213243, 3012042312345015,
   3132405435135105, 4450453120420153, 2354324324021021, 5231501504231234]

theorem validA : Test A := by unfold Test; decide
theorem squareA : ∀ d : Digit, square (hit (chart A) d) = 24 := by decide
theorem countA24 : ∀ d : Digit, RightCount (hit (chart A) d) 24 := by
  unfold RightCount
  decide
theorem countA12 : ∀ d : Digit, RightCount (hit (chart A) d) 12 := by
  unfold RightCount
  decide
theorem countA8 : ∀ d : Digit, RightCount (hit (chart A) d) 8 := by
  unfold RightCount
  decide
theorem countA20 : ∀ d : Digit, RightCount (hit (chart A) d) 20 := by
  unfold RightCount
  decide
theorem validB : Test B := by unfold Test; decide
theorem squareB : ∀ d : Digit, square (hit (chart B) d) = 24 := by decide
theorem countB3 : ∀ d : Digit, RightCount (hit (chart B) d) 3 := by
  unfold RightCount
  decide
theorem countB15 : ∀ d : Digit, RightCount (hit (chart B) d) 15 := by
  unfold RightCount
  decide
theorem countB27 : ∀ d : Digit, RightCount (hit (chart B) d) 27 := by
  unfold RightCount
  decide
theorem validC : Test C := by unfold Test; decide
theorem squareC : ∀ d : Digit, square (hit (chart C) d) = 24 := by decide
theorem countC11 : ∀ d : Digit, RightCount (hit (chart C) d) 11 := by
  unfold RightCount
  decide
theorem countC23 : ∀ d : Digit, RightCount (hit (chart C) d) 23 := by
  unfold RightCount
  decide


def Allowed (r : Nat) : Prop := r=0 ∨ r=3 ∨ r=8 ∨ r=11

theorem allowed_of_dvd (n : Nat) (h : 6 ∣ n * (n+1) / 2) : Allowed (n%12) := by
  have he : (n * (n+1)) % 2 = 0 := by
    rw [Nat.mul_mod, Nat.add_mod]
    have h2 : n%2 = 0 ∨ n%2 = 1 := by omega
    rcases h2 with h2 | h2 <;> rw [h2] <;> decide
  have hz : (n * (n+1)) % 12 = 0 := by omega
  rw [Nat.mul_mod, Nat.add_mod] at hz
  have ht : ∀ r : Fin 12, (r.val * ((r.val + 1%12)%12))%12 = 0 →
      r.val=0 ∨ r.val=3 ∨ r.val=8 ∨ r.val=11 := by decide
  exact ht ⟨n%12, Nat.mod_lt _ (by decide)⟩ hz

def pick (r : Nat) : List Nat := if r=3 then B else if r=11 then C else A

theorem all_sizes (n : Nat) (ha : Allowed (n%12)) (d : Digit) :
    RightCount (hit (cell (seed (pick (n%12)))) d) n := by
  rcases ha with h|h|h|h
  · rw [h, show pick 0=A by rfl, chart_eq validA]
    by_cases hn : n=0
    · subst n; rfl
    · have e : n = 12 + 12 * ((n-12)/12) := by omega
      exact e.symm ▸ progression (chart_period A d) (squareA d) 12 (by decide)
        (countA12 d) (countA24 d) ((n-12)/12)
  · rw [h, show pick 3=B by rfl, chart_eq validB]
    by_cases hn : n=3
    · subst n; exact countB3 d
    · have e : n = 15 + 12 * ((n-15)/12) := by omega
      rw [e]
      exact progression (chart_period B d) (squareB d) 15 (by decide)
        (countB15 d) (countB27 d) _
  · rw [h, show pick 8=A by rfl, chart_eq validA]
    have e : n = 8 + 12 * (n/12) := by omega
    rw [e]
    exact progression (chart_period A d) (squareA d) 8 (by decide)
      (countA8 d) (countA20 d) _
  · rw [h, show pick 11=C by rfl, chart_eq validC]
    have e : n = 11 + 12 * (n/12) := by omega
    rw [e]
    exact progression (chart_period C d) (squareC d) 11 (by decide)
      (countC11 d) (countC23 d) _

theorem selected_strong (n : Nat) (h : 6 ∣ n * (n+1) / 2) :
    StronglyBalanced (takeWord (seed (pick (n%12))) n) := by
  intro t ht d
  have hr : (n-12*t)%12 = n%12 := by omega
  have ha : Allowed ((n-12*t)%12) := hr.symm ▸ allowed_of_dvd n h
  have result := all_sizes (n-12*t) ha d
  rw [hr] at result
  change 12 * occurrences (takeWord (seed (pick (n%12))) (n-12*t)) d = _
  rw [occurrences_take]
  exact result

theorem strongly_balanced_exists (n : Nat) (h : 6 ∣ n * (n+1) / 2) :
    ∃ w : Word n, StronglyBalanced w :=
  ⟨_, selected_strong n h⟩



/- For direct comparison with the ordinary row-by-row definition. -/

def rowCount {n : Nat} (w : Word n) (d : Digit) : Nat :=
  tot n fun i => tot (n-i) fun j => if cell (extend w) i j = d then 1 else 0

theorem triangle_by_rows (f : Nat → Nat → Nat) (n : Nat) :
    triangle f n = tot n (fun i => tot (n-i) (f i)) := by
  unfold triangle
  induction n with
  | zero => rfl
  | succ n ih =>
    have h : tot n (fun i => tot (n+1-i) (f i)) =
        tot n (fun i => tot (n-i) (f i)) + tot n (fun i => f i (n-i)) := by
      rw [← tot_plus]
      apply tot_congr
      intro i hi
      rw [show n+1-i=n-i+1 by omega, tot]
    simp only [tot, ih, diag, h, Nat.sub_self, Nat.add_sub_cancel_left,
      Nat.zero_add, Nat.add_assoc]

theorem rowCount_eq {n : Nat} (w : Word n) (d : Digit) :
    rowCount w d = occurrences w d :=
  (triangle_by_rows (hit (cell (extend w)) d) n).symm

/-- The three short first rows, written independently of the finite tables. -/
def rowA (j : Nat) : Digit :=
  if j < 4 then [2,1,1,3].getD j 0
  else [3,5,5,4,1,0].getD ((j-4)%6) 0

def rowB (j : Nat) : Digit :=
  [4,3,2,4,0,2,1,0,5,4,0,2].getD (j%12) 0

def rowC (j : Nat) : Digit :=
  if j < 4 then [0,4,1,2].getD j 0
  else [1,5,5,4,4,2,1,5,2,4,4,5].getD ((j-4)%12) 0

def shortRow (r : Nat) : Row := if r=3 then rowB else if r=11 then rowC else rowA

theorem seed_of_period (T : List Nat) (x : Row)
    (h : ∀ j, 4 ≤ j → x (j+12) = x j)
    (e : ∀ j : Fin 16, seed T j.val = x j.val) : seed T = x := by
  funext j
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hj : j < 16
    · exact e ⟨j,hj⟩
    · have hl : 4 ≤ j-12 := by omega
      have hp : seed T (j-12+12) = seed T (j-12) := by
        simp only [seed, chart, wrap_period _ hl]
      have hm := ih (j-12) (by omega)
      have hx := h (j-12) hl
      rw [show j-12+12=j by omega] at hp hx
      exact hp.trans (hm.trans hx.symm)

theorem seedA : seed A = rowA := by
  apply seed_of_period
  · intro j hj
    simp only [rowA, if_neg (show ¬j+12 < 4 by omega), if_neg (show ¬j < 4 by omega)]
    rw [show (j+12-4)%6=(j-4)%6 by omega]
  · decide

theorem seedB : seed B = rowB := by
  apply seed_of_period
  · intro j _
    simp only [rowB, show (j+12)%12=j%12 by omega]
  · decide

theorem seedC : seed C = rowC := by
  apply seed_of_period
  · intro j hj
    simp only [rowC, if_neg (show ¬j+12 < 4 by omega), if_neg (show ¬j < 4 by omega)]
    rw [show (j+12-4)%12=(j-4)%12 by omega]
  · decide

theorem selected_eq (r : Nat) : seed (pick r) = shortRow r := by
  unfold pick shortRow
  split
  · exact seedB
  · split
    · exact seedC
    · exact seedA

/-- A single, explicitly specified top word works for every admissible shortening.
    Both the integer formula for the counts and their pairwise equality are given. -/
theorem strong_main (n : Nat) (h : 6 ∣ n * (n+1) / 2) :
    ∃ w : Fin n → Fin 6,
      (∀ i : Fin n, w i = shortRow (n%12) i.val) ∧
      ∀ t : Nat, 12 * t ≤ n →
        let m := n-12*t
        let y := shorten w (Nat.sub_le n (12*t))
        (∀ d : Fin 6, 12 * rowCount y d = m * (m+1)) ∧
        (∀ d e : Fin 6, rowCount y d = rowCount y e) := by
  refine ⟨takeWord (seed (pick (n%12))) n, ?_, ?_⟩
  · intro i
    rw [selected_eq]
    rfl
  · intro t ht
    have hb := selected_strong n h t ht
    dsimp only
    constructor
    · intro d
      rw [rowCount_eq]
      exact hb d
    · intro d e
      rw [rowCount_eq, rowCount_eq]
      exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12) ((hb d).trans (hb e).symm)

theorem strong_iff (n : Nat) :
    (∃ w : Word n, StronglyBalanced w) ↔ 6 ∣ n * (n+1) / 2 := by
  constructor
  · rintro ⟨w,hw⟩
    have h := hw 0 (by omega) 0
    simp only [Nat.mul_zero, Nat.sub_zero] at h
    omega
  · exact strongly_balanced_exists n



/- Equivalence with the equal-multiplicity formulation, for arbitrary words. -/
def res (v : Nat) : Digit := ⟨v%6, Nat.mod_lt _ (by decide)⟩

theorem sum_one : ∀ a : Digit, tot 6 (fun j => if a = res j then 1 else 0) = 1 := by
  decide

theorem tot_const (n c : Nat) : tot n (fun _ => c) = n*c := by
  induction n with
  | zero => simp [tot]
  | succ n ih => simp only [tot, ih, Nat.succ_mul]

theorem diag_total (g : Grid) (s : Nat) :
    tot 6 (fun j => diag (hit g (res j)) s) = s+1 := by
  unfold diag
  rw [tot_swap 6 (s+1) (fun j i => hit g (res j) i (s-i))]
  simp only [hit, sum_one, tot_const, Nat.mul_one]

theorem count_total (g : Grid) (n : Nat) :
    2 * tot 6 (fun j => triangle (hit g (res j)) n) = n*(n+1) := by
  unfold triangle
  induction n with
  | zero => rfl
  | succ n ih =>
    have lastTerm (f : Nat → Nat) : tot (n+1) f = tot n f + f n := by rw [tot]
    simp only [lastTerm, tot_plus, diag_total]
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at ih ⊢
    omega

theorem balanced_iff_equal {n : Nat} (w : Word n) :
    Balanced w ↔ ∀ d e : Digit, rowCount w d = rowCount w e := by
  constructor
  · intro hb d e
    rw [rowCount_eq, rowCount_eq]
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 12) ((hb d).trans (hb e).symm)
  · intro h d
    have ht := count_total (cell (extend w)) n
    change 2 * tot 6 (fun j => occurrences w (res j)) = n*(n+1) at ht
    have he : tot 6 (fun j => occurrences w (res j)) = tot 6 (fun _ => occurrences w d) := by
      apply tot_congr
      intro j _
      rw [← rowCount_eq, ← rowCount_eq]
      exact h _ _
    rw [he, tot_const] at ht
    omega

/-- Definition 3 of Chappelon and Eliahou at modulus 6, in row order. -/
def EqualPrefixes {n : Nat} (w : Word n) : Prop :=
  ∀ t : Nat, t ≤ n / 12 →
    let y := shorten w (Nat.sub_le n (12*t))
    ∀ d e : Fin 6, rowCount y d = rowCount y e

theorem strong_def_iff {n : Nat} (w : Word n) :
    StronglyBalanced w ↔ EqualPrefixes w := by
  constructor
  · intro h t ht
    exact (balanced_iff_equal _).mp (h t (by omega))
  · intro h t ht
    exact (balanced_iff_equal _).mpr (h t (by omega))

theorem molluzzo_mod_six (n : Nat) :
    (∃ w : Fin n → Fin 6, EqualPrefixes w) ↔ 6 ∣ n * (n+1) / 2 := by
  rw [← strong_iff]
  exact exists_congr fun w => (strong_def_iff w).symm

#check strong_main
#check molluzzo_mod_six
#print axioms positive_sum
#print axioms validA
#print axioms validB
#print axioms validC
#print axioms strongly_balanced_exists
#print axioms strong_main
#print axioms strong_def_iff
#print axioms molluzzo_mod_six
end Molluzzo
