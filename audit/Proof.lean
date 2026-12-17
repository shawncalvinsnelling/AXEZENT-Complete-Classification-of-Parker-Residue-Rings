import Std
open Lean.Grind
theorem centered {R : Type} [CommRing R] (a b c d e f g h i s : R)
(r : a+b+c=s) (t : d+e+f=s) (u : g+h+i=s)
(v : a+d+g=s) (w : b+e+h=s) (x : c+f+i=s)
(y : a+e+i=s) (z : c+e+g=s) :
 s = 3*e ∧ b = 3*e-a-c ∧ d=e+c-a ∧ f=e+a-c ∧ g=2*e-c ∧ h=a+c-e ∧ i=2*e-a := by
  have hs : s = 3*e := by grind
  refine ⟨hs, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · clear t u v w x y z
    grind
  · clear r t u w x y
    grind
  · clear r t u v w z
    grind
  · clear r t u v w x y
    grind
  · clear t u v x y z
    grind
  · clear r t u v w x z
    grind

theorem construct {R : Type} [CommRing R] (e a b : R) :
    let A := e+a
    let B := e-a-b
    let C := e+b
    let D := e+b-a
    let F := e+a-b
    let G := e-b
    let H := e+a+b
    let I := e-a
    A+B+C=3*e ∧ D+e+F=3*e ∧ G+H+I=3*e ∧ A+D+G=3*e ∧ B+e+H=3*e ∧
    C+F+I=3*e ∧ A+e+I=3*e ∧ C+e+G=3*e := by
  dsimp
  grind

-- Boolean tables have n entries. Every index below is reduced modulo n.
def squares (n : Nat) : Array Bool := Id.run do
  let mut sq := Array.replicate n false
  for j in [:n] do
    sq := sq.set! (j*j%n) true
  return sq

def offsets (n e : Nat) (sq : Array Bool) : List Nat := Id.run do
  let mut xs := []
  for x in [1:(n+1)/2] do
    if sq[(e+x)%n]! && sq[(e+n-x)%n]! then xs := x :: xs
  return xs

def good (n e a b : Nat) (sq : Array Bool) : Bool :=
  let r := a+b
  let t := a-b
  sq[(e+r)%n]! && sq[(e+n-r)%n]! && sq[(e+t)%n]! && sq[(e+n-t)%n]! &&
  [0,a,n-a,b,n-b,r,n-r,t,n-t].eraseDups.length == 9

#print axioms centered
#print axioms construct

-- Squared form of the cutoff. The product (p-20000)(p+2463) is nonnegative.
theorem cutoff (p : Nat) (hp : p ≥ 20000) :
    448 < p ∧ 129^2*p < (p-448)^2 := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hp
  subst p
  have h : 20000+d-448 = 19552+d := by omega
  rw [h]
  have he : (19552+d)^2 = 129^2*(20000+d) + 49460704 + 22463*d + d*d := by grind
  omega

-- Lift a simple root by one digit, given a Bezout inverse of 2r modulo p.
theorem liftOdd (p m r x u v t w : Int) (hm : m = p*w)
    (h : x-r*r = m*t) (inv : 2*r*u = 1+p*v) :
    m*p ∣ x - (r+m*t*u)^2 := by
  refine ⟨-t*v-w*t^2*u^2, ?_⟩
  grind

-- Add 2^(j-1) = 4w for j ≥ 3. For odd r the change is 2^j mod 2^(j+1).
theorem toggle (w s : Int) :
    16*w ∣ ((2*s+1+4*w)^2-(2*s+1)^2-8*w) := by
  exact ⟨s+w, by grind⟩

-- CRT surjectivity and exact equality test, given Bezout coefficients.
theorem combine (m n u v a b : Int) (h : m*u+n*v=1) :
    ∃ x : Int, m ∣ x-a ∧ n ∣ x-b := by
  exact ⟨a*n*v + b*m*u, ⟨(b-a)*u, by grind⟩, ⟨(a-b)*v, by grind⟩⟩

theorem collision (m n u v d : Int) (h : m*u+n*v=1) :
    m*n ∣ d ↔ m ∣ d ∧ n ∣ d := by
  constructor
  · rintro ⟨k,rfl⟩
    exact ⟨⟨n*k, by grind⟩, ⟨m*k, by grind⟩⟩
  · rintro ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨b*u+a*v, by grind⟩

def possible (n e : Nat) (sq : Array Bool) : Bool :=
  let xs := offsets n e sq
  xs.any fun a => xs.any fun b => b < a && good n e a b sq

def hasSquare (n : Nat) : Bool :=
  let sq := squares n
  (List.range n).any fun e => sq[e]! && possible n e sq

-- Test all odd primes directly at normalized centers, no CSV input.
def primeExceptions : List Nat := Id.run do
  let mut out := []
  for p in [3:20001:2] do
    let mut prime := true
    for d in [3:p:2] do
      if d*d > p then break
      if p%d == 0 then
        prime := false
        break
    if prime then
      let sq := squares p
      if !(possible p 1 sq || possible p 0 sq) then out := p :: out
  return out.reverse

theorem smallPrimes : primeExceptions = [3,5,7,11,13,17,19,23,31,43,47,67] := by
  native_decide

-- Recompute all collision masks, including locally repeated entries.
def localMasks (n : Nat) : List Nat := Id.run do
  let sq := squares n
  let mut out : List Nat := []
  for e in [:n] do
    if !sq[e]! then continue
    for a in [:n] do
      if !(sq[(e+a)%n]! && sq[(e+n-a)%n]!) then continue
      for b in [:n] do
        let z := [a,n-a,b,n-b,a+b,2*n-a-b,n+a-b,n+b-a,0].map (· % n)
        if z.all (fun t => sq[(e+t)%n]!) then
          let mut mask := 0
          for i in [:9] do
            for j in [:i] do
              mask := 2*mask + (if z[i]! == z[j]! then 1 else 0)
          if !out.contains mask then out := mask :: out
  return out

def groups : List (List Nat) :=
  [[2,4,8,16,32,64],[3,9],[5,25],[7,49],[11],[13],[17],[19],[23],[31],[43],[47],[67]]

def survivors : List Nat := Id.run do
  let mut states : List (Nat × List Nat) := [(1,[2^36-1])]
  for powers in groups do
    let old := states
    for q in powers do
      let ms := localMasks q
      for (m,prev) in old do
        let joined := prev.flatMap fun a => ms.map (fun b => a &&& b)
        if !joined.contains 0 then states := (m*q, joined.eraseDups) :: states
  return ((states.map Prod.fst).filter (· > 1)).mergeSort

def table : List Nat :=
[2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 30, 31, 32, 33, 34, 36, 38, 39, 40, 42, 43, 44, 46, 47, 48, 49, 51, 52, 56, 57, 60, 62, 64, 66, 67, 68, 69, 72, 75, 76, 78, 80, 84, 86, 88, 92, 93, 94, 96, 100, 102, 104, 112, 114, 120, 124, 129, 132, 134, 136, 138, 141, 144, 147, 152, 156, 168, 172, 176, 184, 186, 188, 192, 196, 201, 204, 208, 228, 240, 248, 258, 264, 268, 272, 276, 282, 300, 304, 312, 336, 344, 368, 372, 376, 402, 408, 456, 496, 516, 528, 536, 552, 564, 588, 624, 688, 744, 752, 804, 816, 912, 1032, 1072, 1104, 1128, 1488, 1608, 2064, 2256, 3216]

theorem cardinality : (groups.foldl (fun t g => t * (g.length + 1)) 1) - 1 = 96767 := by decide
theorem classificationRun : survivors = table := by native_decide
theorem directNegatives : table.all (fun n => !(hasSquare n)) = true := by native_decide
theorem extrema : table.length = 136 ∧ table.getLast? = some 3216 ∧
    (table.filter (· % 2 == 1)).length = 28 ∧
    (table.filter (· % 2 == 1)).getLast? = some 201 := by native_decide

#print axioms cutoff
#print axioms liftOdd
#print axioms toggle
#print axioms combine
#print axioms collision
#print axioms smallPrimes
#print axioms classificationRun
#print axioms directNegatives
#print axioms extrema

-- An inverse modulo p persists throughout the lift, including when x is negative.
theorem allOdd (p r x u v t : Int) (h : x-r*r = p*t) (inv : 2*r*u = 1+p*v)
    (k : Nat) : ∃ y z : Int, x-y*y = p^(k+1)*z ∧ ∃ w : Int, 2*y*u = 1+p*w := by
  induction k with
  | zero => exact ⟨r,t,by grind,v,inv⟩
  | succ k ih =>
    obtain ⟨y,z,hy,w,hw⟩ := ih
    have hp : p^(k+1) = p*p^k := by rw [Int.pow_succ, Int.mul_comm]
    obtain ⟨j,hj⟩ := liftOdd p (p^(k+1)) y x u w z (p^k) hp hy hw
    refine ⟨y+p^(k+1)*z*u, j, ?_, w+2*p^k*z*u^2, ?_⟩
    · rw [Int.pow_succ p (k+1), ← show ∀ a : Int, a^2 = a*a from fun a => by grind]
      exact hj
    · rw [hp]
      grind

-- Every 1+8t is a square at every precision ≥ 3.
theorem allTwo (t : Int) (k : Nat) :
    ∃ s z : Int, 1+8*t-(2*s+1)^2 = (8*2^k)*z := by
  induction k with
  | zero => exact ⟨0,t,by grind⟩
  | succ k ih =>
    obtain ⟨s,z,h⟩ := ih
    rw [Int.pow_succ]
    have hz : z = 2*(z/2) ∨ z = 2*(z/2)+1 := by omega
    rcases hz with he|ho
    · exact ⟨s,z/2,by grind⟩
    · obtain ⟨w,hw⟩ := toggle (2^k) s
      exact ⟨s+2*2^k,z/2-w,by grind⟩

-- Coefficient in the character expansion and the 7 excluded offsets.
theorem weight : 6*0+15*1+20*2+15*3+6*4+1*5 = 129 ∧ 7*2^6 = 448 := by decide

#print axioms allOdd
#print axioms allTwo

-- Any nine shifts as in the construction are pairwise distinct under
-- these exclusions in a ring where doubling is injective.
set_option maxHeartbeats 4000000 in
theorem distinct {R : Type} [CommRing R] (a b : R)
    (noTwo : ∀ x : R, 2*x = 0 → x = 0) (ha : a ≠ 0)
    (h0 : b ≠ 0) (h1 : b ≠ a) (h2 : b ≠ -a)
    (h3 : b ≠ 2*a) (h4 : b ≠ -(2*a)) (h5 : 2*b ≠ a) (h6 : 2*b ≠ -a) :
    [a,-a-b,b,b-a,0,a-b,-b,a+b,-a].Nodup := by
  have h7 : 2*a ≠ 0 := fun t => ha (noTwo a t)
  have h8 : 2*b ≠ 0 := fun t => h0 (noTwo b t)
  have h9 : 2*(a+b) ≠ 0 := by
    intro t
    have := noTwo _ t
    clear t noTwo
    grind
  have h10 : 2*(a-b) ≠ 0 := by
    intro t
    have := noTwo _ t
    clear t noTwo
    grind
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, _root_.not_or, and_true]
  repeat' apply And.intro
  all_goals clear noTwo
  all_goals grind

-- Roots of 1 ± (b+t) for t = 0, ±a.
set_option maxHeartbeats 2000000 in
theorem sixRoots {R : Type} [CommRing R] (a : R)
    (noTwo : ∀ x : R, 2*x = 0 → x = 0) (one : (1:R) ≠ 0)
    (ha : a ≠ 0) (hp : a ≠ 1) (hm : a ≠ -1) (ht : a ≠ 2) (hu : a ≠ -2) :
    [1,-1,1-a,-1-a,1+a,-1+a].Nodup := by
  have h1 : 2*(1:R) ≠ 0 := fun h => one (noTwo _ h)
  have h2 : 2*a ≠ 0 := fun h => ha (noTwo _ h)
  have h3 : 2*(a-1) ≠ 0 := by
    intro t
    have := noTwo _ t
    clear t noTwo
    grind
  have h4 : 2*(a+1) ≠ 0 := by
    intro t
    have := noTwo _ t
    clear t noTwo
    grind
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
    or_false, _root_.not_or, and_true]
  repeat' apply And.intro
  all_goals clear noTwo
  all_goals try grind
  all_goals intro eq; apply h1; clear one ha hp hm ht hu h1 h2 h3 h4; grind

#print axioms distinct
#print axioms sixRoots

-- A sufficient witness predicate: the eight integer sums agree exactly.
-- No converse for arbitrary integer representatives is assumed.
def Witness (m : Int) (f : Fin 9 → Int) : Prop :=
  (∀ i, ∃ r : Int, m ∣ f i - r*r) ∧
  (∀ i j, m ∣ f i - f j → i = j) ∧
  (∀ i j k : Fin 9, [i,j,k] ∈
    [[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],[0,4,8],[2,4,6]] →
    f i+f j+f k = 3*f 4)

-- Multiply the entire array by d², solving both local requirements at once.
theorem extend (m d u v : Int) (bez : m*u+d*v=1)
    (f : Fin 9 → Int) (hf : Witness m f) : Witness (m*d) (fun i => d*d*f i) := by
  obtain ⟨hs,hd,hl⟩ := hf
  refine ⟨?_,?_,?_⟩
  · intro i
    obtain ⟨r,k,h⟩ := hs i
    exact ⟨d*r,d*k,by grind⟩
  · intro i j h
    obtain ⟨k,hk⟩ := h
    apply hd
    refine ⟨(f i-f j)*u*(1+d*v)+d*k*v^2, ?_⟩
    grind
  · intro i j k mem
    have eq := hl i j k mem
    grind

def coeff (i : Fin 9) : Int := [1,-4,3,2,0,-2,-3,4,-1][i.val]!

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem progression (h q : Int) (nz : h ≠ 0) (large : 9 ≤ q)
    (sq : ∀ t : Int, ∃ r : Int, h*q ∣ 1+h*t-r*r) :
    Witness (h*q) (fun i => 1+h*coeff i) := by
  refine ⟨fun i => sq (coeff i), ?_, ?_⟩
  · intro i j hh
    have small : ∀ i j : Fin 9, (coeff i-coeff j).natAbs ≤ 8 := by decide
    have inj : ∀ i j : Fin 9, coeff i = coeff j → i = j := by decide
    have e : 1+h*coeff i-(1+h*coeff j) = h*(coeff i-coeff j) := by grind
    rw [e] at hh
    have t := small i j
    have zero := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (Int.dvd_of_mul_dvd_mul_left nz hh) (by omega)
    exact inj i j (by omega)
  · intro i j k mem
    have sums : ∀ i j k : Fin 9, [i,j,k] ∈
        [[0,1,2],[3,4,5],[6,7,8],[0,3,6],[1,4,7],[2,5,8],[0,4,8],[2,4,6]] →
        coeff i + coeff j + coeff k = 3*coeff 4 := by decide +kernel
    have eq := sums i j k mem
    grind

theorem oddConstruction (p u v : Int) (nz : p ≠ 0) (inv : 2*u = 1+p*v)
    (k : Nat) (big : 9 ≤ p^k) :
    Witness (p*p^k) (fun i => 1+p*coeff i) := by
  apply progression p _ nz big
  intro t
  obtain ⟨r,z,h,_⟩ := allOdd p 1 (1+p*t) u v t (by grind) (by grind) k
  rw [Int.pow_succ, Int.mul_comm (p^k)] at h
  exact ⟨r,z,h⟩

theorem twoConstruction (k : Nat) (big : 9 ≤ (2:Int)^k) :
    Witness (8*2^k) (fun i => 1+8*coeff i) := by
  apply progression 8 _ (by decide) big
  intro t
  obtain ⟨r,z,h⟩ := allTwo t k
  exact ⟨2*r+1,z,by grind⟩

#print axioms extend
#print axioms oddConstruction
#print axioms twoConstruction

-- Shift every integer representative by the same multiple of p, so a
-- possible zero entry stays exactly zero. The second hypothesis supplies
-- simple roots for all other entries of the shifted array.
theorem liftWitness (p c : Int) (f : Fin 9 → Int) (hf : Witness p f)
    (roots : ∀ i, f i+c = 0 ∨ ∃ r t u v : Int,
      f i+c-r*r = p*t ∧ 2*r*u = 1+p*v)
    (k : Nat) : Witness (p^(k+1)) (fun i => f i+c) := by
  obtain ⟨_,hd,hl⟩ := hf
  refine ⟨?_,?_,?_⟩
  · intro i
    rcases roots i with h|⟨r,t,u,v,hr,hu⟩
    · exact ⟨0,0,by grind⟩
    · obtain ⟨y,z,h,_⟩ := allOdd p r (f i+c) u v t hr hu k
      exact ⟨y,z,h⟩
  · rintro i j ⟨t,ht⟩
    rw [Int.pow_succ] at ht
    exact hd i j ⟨p^k*t,by grind⟩
  · intro i j l mem
    have h := hl i j l mem
    grind

-- Extract the two maxima from a membership description of the failures.
theorem maxima (P : Nat → Prop)
    (link : ∀ n, P n ↔ n ∈ survivors) :
    P 3216 ∧ P 201 ∧ (∀ n, P n → n ≤ 3216) ∧
    (∀ n, P n → n % 2 = 1 → n ≤ 201) := by
  have t : ∀ n, P n ↔ n ∈ table := by
    intro n
    rw [link, classificationRun]
  have bound : table.all (fun n => n ≤ 3216 && (n%2 != 1 || n ≤ 201)) = true := by
    native_decide
  have hb (n : Nat) (h : P n) := List.all_eq_true.mp bound n ((t n).mp h)
  refine ⟨(t _).mpr (by native_decide), (t _).mpr (by native_decide), ?_, ?_⟩
  · intro n h
    have e := hb n h
    simp at e
    exact e.1
  · intro n h odd
    have e := hb n h
    simp [odd] at e
    exact e.2

#print axioms liftWitness
#print axioms maxima
