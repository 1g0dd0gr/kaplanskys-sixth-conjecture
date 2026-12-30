/-
Copyright (c) 2026 1goddogr. All rights reserved.
Released under the Apache License, Version 2.0.
SPDX-License-Identifier: Apache-2.0
Authors: 1goddogr

Source: 1goddogr, "Kaplansky's sixth conjecture",
Hexagon 2612.01429v1 (December 12, 2026).
https://hexagonmath.org/2612.01429v1
-/
module

public import LeanK6.Rigidity.PeriodMaps.AdjoiningRoots

@[expose] public section

/-!
# The normal-crossing image complex for commuting finite monodromy

For ordered meridians with actions Tᵢ, the term indexed by a subset S is
the image of the product of (Tᵢ − 1) for i ∈ S. Encode subsets by bit strings.
Prepending a meridian gives the differential (u,v) ↦ (du, (T − 1)u − dv).
In the image subcomplex the second component has the form (T − 1)w for
w in the smaller complex.

We compute the differential and its square and prove exactness in
this algebraic model. The equality of extensions for finite monodromy
is a separate statement. To compare sheaves one also needs to identify
the cubical model with a stalk and to construct a map compatible with
these identifications.
-/

noncomputable section
namespace LeanK6.PeriodMaps.ImageComplex

variable {K V G : Type*} [Field K] [AddCommGroup V] [Module K V] [CommGroup G]
variable (T : G →* Module.End K V)

abbrev Cube (V : Type*) := List Bool → V

def side (b : Bool) (c : Cube V) : Cube V := fun s => c (b::s)

def pair (u v : Cube V) : Cube V
  | [] => 0
  | false::s => u s
  | true::s => v s

@[simp] theorem fst_pair (u v : Cube V) : side false (pair u v) = u := rfl
@[simp] theorem snd_pair (u v : Cube V) : side true (pair u v) = v := rfl

omit [AddCommGroup V] in
theorem cube_ext {c z : Cube V} (h : c [] = z [])
    (h₀ : side false c = side false z) (h₁ : side true c = side true z) : c = z := by
  funext s
  cases s with
  | nil => exact h
  | cons b s => cases b
                · exact congrFun h₀ s
                · exact congrFun h₁ s

def op (f : Module.End K V) (c : Cube V) : Cube V := f ∘ c

@[simp] theorem op_zero (f : Module.End K V) : op f 0 = 0 := by
  funext; simp [op]

theorem op_add (f : Module.End K V) (c z : Cube V) :
    op f (c + z) = op f c + op f z := by funext; simp [op]

theorem op_sub (f : Module.End K V) (c z : Cube V) :
    op f (c - z) = op f c - op f z := by funext; simp [op]

theorem op_comm {f g : Module.End K V} (h : Commute f g) (c : Cube V) :
    op f (op g c) = op g (op f c) := by
  funext s
  exact LinearMap.congr_fun h.eq (c s)

def δ (a : G) : Module.End K V := T a - 1

def d : List G → Cube V → Cube V
  | [],_ => 0
  | a::l,c => pair (d l (side false c)) (op (δ T a) (side false c) - d l (side true c))

/-- The image condition is imposed simultaneously in all directions.
At length zero the only possibly nonzero entry is indexed by []. -/
def Good : List G → Cube V → Prop
  | [],c => ∀ b s, c (b::s) = 0
  | a::l,c => c [] = 0 ∧ Good l (side false c) ∧
      ∃ w, Good l w ∧ side true c = op (δ T a) w

theorem good_zero (l : List G) : Good T l 0 := by
  induction l with
  | nil => exact fun _ _ => rfl
  | cons a l ih => exact ⟨rfl,ih,0,ih,(op_zero _).symm⟩

theorem good_sub {l : List G} {c z : Cube V}
    (hc : Good T l c) (hz : Good T l z) : Good T l (c - z) := by
  induction l generalizing c z with
  | nil =>
    intro b s
    rw [Pi.sub_apply,hc b s,hz b s,sub_zero]
  | cons a l ih =>
    obtain ⟨u,p,w,q,h⟩ := hc
    obtain ⟨v,r,y,t,k⟩ := hz
    refine ⟨by rw [Pi.sub_apply,u,v,sub_zero],ih p r,w-y,ih q t,?_⟩
    change side true c - side true z = _
    rw [h,k,op_sub]

theorem good_add {l : List G} {c z : Cube V}
    (hc : Good T l c) (hz : Good T l z) : Good T l (c + z) := by
  simpa only [sub_sub_cancel, sub_zero, sub_neg_eq_add, zero_sub] using
    good_sub T hc (good_sub T (good_zero T l) hz)

theorem d_zero (l : List G) : d T l 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [d,show side false (0 : Cube V) = 0 from rfl,show side true (0 : Cube V) = 0 from rfl,
      op_zero,ih,sub_zero]
    apply cube_ext <;> rfl

theorem d_add (l : List G) (c z : Cube V) :
    d T l (c + z) = d T l c + d T l z := by
  induction l generalizing c z with
  | nil => simp [d]
  | cons a l ih =>
    rw [d,d,d]
    apply cube_ext
    · simp [pair]
    · exact ih _ _
    · change op (δ T a) (side false c + side false z) -
        d T l (side true c + side true z) =
        (op (δ T a) (side false c) - d T l (side true c)) +
        (op (δ T a) (side false z) - d T l (side true z))
      rw [op_add, ih]
      abel

theorem d_sub (l : List G) (c z : Cube V) :
    d T l (c - z) = d T l c - d T l z := by
  rw [eq_sub_iff_add_eq, ← d_add, sub_add_cancel]

def Compatible (f : Module.End K V) : Prop := ∀ g, Commute f (δ T g)

theorem compatible_delta (a : G) : Compatible T (δ T a) := by
  intro b
  have h : Commute (T a) (T b) := (Commute.all a b).map T
  exact (h.sub_right (Commute.one_right _)).sub_left (Commute.one_left _)

theorem good_map {f : Module.End K V} (hf : Compatible T f)
    {l : List G} {c : Cube V} (h : Good T l c) : Good T l (op f c) := by
  induction l generalizing c with
  | nil =>
    intro b s
    change f (c (b::s)) = 0
    rw [h b s,map_zero]
  | cons a l ih =>
    obtain ⟨p,q,w,r,u⟩ := h
    refine ⟨?_,ih q,op f w,ih r,?_⟩
    · change f (c []) = 0
      rw [p,map_zero]
    · change op f (side true c) = _
      rw [u,op_comm (hf a)]

theorem d_map {f : Module.End K V} (hf : Compatible T f)
    (l : List G) (c : Cube V) : d T l (op f c) = op f (d T l c) := by
  induction l generalizing c with
  | nil => rw [d,d,op_zero]
  | cons a l ih =>
    rw [d,d]
    apply cube_ext
    · exact (map_zero f).symm
    · exact ih _
    · change op (δ T a) (op f (side false c)) - d T l (op f (side true c)) =
        op f (op (δ T a) (side false c) - d T l (side true c))
      rw [op_sub, op_comm (hf a), ih]

theorem square_zero (l : List G) (c : Cube V) :
    d T l (d T l c) = 0 := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih =>
    rw [d]
    apply cube_ext
    · rfl
    · exact ih _
    · change op (δ T a) (d T l (side false c)) -
        d T l (op (δ T a) (side false c) - d T l (side true c)) = 0
      rw [d_sub, d_map T (compatible_delta T a), ih, sub_zero, sub_self]

theorem d_good {l : List G} {c : Cube V} (h : Good T l c) :
    Good T l (d T l c) := by
  induction l generalizing c with
  | nil => exact good_zero T []
  | cons a l ih =>
    obtain ⟨_,q,w,r,u⟩ := h
    refine ⟨rfl,ih q,side false c - d T l w,good_sub T q (ih r),?_⟩
    change op (δ T a) (side false c) - d T l (side true c) = _
    rw [u,d_map T (compatible_delta T a),op_sub]


/-- Empty subset coefficient in a cube with l.length bits. -/
def base (l : List G) := List.replicate l.length false

def constant (l : List G) (x : V) : Cube V := fun s => if s = base l then x else 0

omit [CommGroup G] in
theorem base_cons (a : G) (l : List G) : base (a::l) = false :: base l := by
  simp [base, List.replicate_succ]

omit [CommGroup G] in
theorem side_const (a : G) (l : List G) (x : V) :
    constant (a::l) x = pair (constant l x) 0 := by
  funext s
  cases s with
  | nil => simp [constant, base_cons, pair]
  | cons b s => cases b <;> simp [constant, base_cons, pair]

omit [CommGroup G] in
theorem const_map (l : List G) (x : V) (f : Module.End K V) :
    op f (constant l x) = constant l (f x) := by
  funext s
  by_cases h : s = base l <;> simp [op,constant,h]

theorem const_good (l : List G) (x : V) : Good T l (constant l x) := by
  induction l with
  | nil => intro b s; simp [constant,base]
  | cons a l ih =>
    rw [side_const]
    exact ⟨rfl,ih,0,good_zero T _,(op_zero _).symm⟩

theorem const_closed (l : List G) (x : V) (hx : ∀ a ∈ l, T a x = x) :
    d T l (constant l x) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have hd : δ T a x = 0 := sub_eq_zero.mpr (hx a (List.mem_cons_self ..))
    have hc : constant l (0:V) = 0 := by funext; simp [constant]
    rw [side_const, d, fst_pair,snd_pair,ih (fun b hb => hx b (List.mem_cons_of_mem _ hb)),
      const_map,hd,hc,d_zero,sub_zero]
    apply cube_ext <;> rfl

theorem base_exact (l : List G) (c : Cube V) : d T l c (base l) = 0 := by
  induction l generalizing c with
  | nil => rfl
  | cons a l ih =>
    rw [base_cons]
    exact ih _

def avg (m : ℕ) (a : G) : Module.End K V := (m : K)⁻¹ • ∑ j ∈ Finset.range m, T a ^ j

theorem avg_compatible (m : ℕ) (a : G) : Compatible T (avg T m a) := by
  intro b
  apply Commute.smul_left
  apply Commute.sum_left
  intro i _
  exact (((Commute.all a b).map T).pow_left i).sub_right (Commute.one_right _)

theorem avg_range (m : ℕ) (a : G) (h : T a ^ m = 1) : δ T a * avg T m a = 0 := by
  unfold δ avg
  rw [mul_smul_comm, Finset.mul_sum]
  simp only [sub_mul,one_mul, ← pow_succ']
  rw [Finset.sum_range_sub (fun i => T a ^ i),h,pow_zero,sub_self,smul_zero]

variable [CharZero K]

theorem avg_fixed (m : ℕ) (hm : m ≠ 0) (a : G) (x : V) (hx : T a x = x) :
    avg T m a x = x := by
  have eq (i : ℕ) : (T a ^ i) x = x := by
    induction i with
    | zero => rw [pow_zero, one_apply_eq_self]
    | succ i ih => rw [pow_succ, mul_apply_eq_comp, hx, ih]
  simp only [avg,LinearMap.smul_apply,LinearMap.sum_apply,eq,Finset.sum_const,Finset.card_range,
    ← Nat.cast_smul_eq_nsmul K]
  exact inv_smul_smul₀ (Nat.cast_ne_zero.mpr hm) x

/-- Full contraction argument. Write a closed cochain as (u, (T−1)v).
Then u−dv is closed and T-fixed. Decompose u−dv inductively. Average
its primitive to keep it T-fixed, and add v to that primitive.
Its differential plus the constant cochain recovers both components. -/
theorem decompose (m : ℕ) (hm : m ≠ 0) (tors : ∀ a, T a ^ m = 1)
    {l : List G} {c : Cube V} (hc : Good T l c) (closed : d T l c = 0) :
    (∀ a ∈ l, T a (c (base l)) = c (base l)) ∧
      ∃ w, Good T l w ∧ c = constant l (c (base l)) + d T l w := by
  induction l generalizing c with
  | nil =>
    refine ⟨by simp,0,good_zero T _,?_⟩
    rw [d_zero,add_zero]
    funext s
    cases s with
    | nil => simp [constant, base]
    | cons b s => simpa [constant,base] using hc b s
  | cons a l ih =>
    obtain ⟨cn,hu,v,hv,h₁⟩ := hc
    let u := side false c
    have du : d T l u = 0 := congrArg (side false) closed
    have dc : op (δ T a) u - d T l (side true c) = 0 := congrArg (side true) closed
    let z := u - d T l v
    have hz : Good T l z := good_sub T hu (d_good T hv)
    have dz : d T l z = 0 := by rw [show z = _ from rfl,d_sub,du,square_zero,sub_zero]
    have fz : ∀ s, T a (z s) = z s := by
      rw [h₁,d_map T (compatible_delta T a),← op_sub] at dc
      intro s
      exact sub_eq_zero.mp (congrFun dc s)
    obtain ⟨fx,w,hw,eqw⟩ := ih hz dz
    have e : c (base (a::l)) = z (base l) := by
      rw [base_cons]
      change u (base l) = (u - d T l v) (base l)
      rw [Pi.sub_apply,base_exact,sub_zero]
    rw [e]
    refine ⟨?_,pair (v + op (avg T m a) w) 0,?_,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | h
      · exact fz _
      · exact fx b h
    · exact ⟨rfl,good_add T hv (good_map T (avg_compatible T m a) hw),0,
        good_zero T _,(op_zero _).symm⟩
    · have H : op (avg T m a) z = z := funext (fun s => avg_fixed T m hm a (z s) (fz s))
      have ez := congrArg (op (avg T m a)) eqw
      rw [H,op_add,const_map,avg_fixed T m hm a _ (fz _)] at ez
      have kill : op (δ T a) (op (avg T m a) w) = 0 :=
        funext (fun s => LinearMap.congr_fun (avg_range T m a (tors a)) (w s))
      rw [side_const,d,fst_pair,snd_pair,d_add, d_map T (avg_compatible T m a),d_zero,
        op_add,kill,add_zero,sub_zero]
      apply cube_ext
      · simp [pair,cn]
      · change u = constant l (z (base l)) + (d T l v + op (avg T m a) (d T l w))
        change u - d T l v = _ at ez
        rw [add_comm (d T l v), ← add_assoc, ← ez, sub_add_cancel]
      · change side true c = 0 + op (δ T a) v
        rw [zero_add,h₁]


section Grade

omit [CharZero K] [CommGroup G]

/-- Projection to a single cohomological degree. -/
def part (q : ℕ) (c : Cube V) : Cube V :=
  fun s => if s.count true = q then c s else 0

theorem part_id (q : ℕ) (c : Cube V) : part q (part q c) = part q c := by
  funext s
  by_cases h : s.count true = q <;> simp [part,h]

theorem part_sub (q : ℕ) (c z : Cube V) : part q (c-z) = part q c - part q z := by
  funext s
  by_cases h : s.count true = q <;> simp [part,h]

theorem part_op (q : ℕ) (f : Module.End K V) (c : Cube V) :
    part q (op f c) = op f (part q c) := by
  funext s
  by_cases h : s.count true = q <;> simp [part,h,op]

theorem side_false (q : ℕ) (c : Cube V) :
    side false (part q c) = part q (side false c) := by
  funext s
  simp [side,part]

theorem side_true (q : ℕ) (c : Cube V) :
    side true (part (q+1) c) = part q (side true c) := by
  funext s
  simp [side,part]

theorem true_zero (c : Cube V) : side true (part 0 c) = 0 := by
  funext s
  simp [side,part]

theorem part_zero (q : ℕ) : part q (0 : Cube V) = 0 := by funext; simp [part]

theorem base_weight (l : List G) : (base l).count true = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [base_cons];simpa using ih

theorem pos_base (l : List G) (q : ℕ) (c : Cube V) :
    part (q+1) c (base l) = 0 := by simp [part,base_weight]

end Grade

omit [CharZero K] in
theorem part_good {l : List G} {c : Cube V} (hc : Good T l c) (q : ℕ) :
    Good T l (part q c) := by
  induction l generalizing q c with
  | nil =>
    intro b s
    simp only [part,hc b s,ite_self]
  | cons a l ih =>
    obtain ⟨u,p,w,r,h⟩ := hc
    refine ⟨by simp [part,u],by rw [side_false]; exact ih p _,?_⟩
    cases q with
    | zero => exact ⟨0,good_zero T _,(true_zero c).trans (op_zero _).symm⟩
    | succ q => exact ⟨part q w,ih r q,by rw [side_true,h,part_op]⟩

omit [CharZero K] in
theorem grade_d (q : ℕ) (l : List G) (c : Cube V) :
    part (q+1) (d T l c) = d T l (part q c) := by
  induction l generalizing q c with
  | nil => exact part_zero _
  | cons a l ih =>
    rw [d,d]
    apply cube_ext
    · simp [part,pair]
    · rw [side_false,fst_pair,ih,fst_pair,side_false]
    · rw [side_true,snd_pair,part_sub,part_op,snd_pair,side_false]
      cases q with
      | zero =>
        rw [true_zero,d_zero]
        have e (t : List G) (z : Cube V) : part 0 (d T t z) = 0 := by
          induction t generalizing z with
          | nil => exact part_zero _
          | cons a t it =>
            apply cube_ext
            · simp [part,d,pair]
            · rw [side_false,d,fst_pair,it]; rfl
            · exact true_zero _
        rw [e]
      | succ q => rw [ih, side_true]

omit [CharZero K] in
theorem at_zero {l : List G} {c : Cube V} (hc : Good T l c) :
    part 0 c = constant l (c (base l)) := by
  induction l generalizing c with
  | nil =>
    funext s
    cases s with
    | nil => simp [part,constant,base]
    | cons b s => simp [part,constant,base,hc b s]
  | cons a l ih =>
    obtain ⟨p,h,_⟩ := hc
    rw [side_const,base_cons]
    apply cube_ext
    · simp [part,pair,p]
    · rw [side_false,fst_pair,ih h]; rfl
    · exact true_zero _

/-- A closed cochain of positive degree admits a primitive in the preceding degree. -/
theorem exact_positive (m : ℕ) (hm : m ≠ 0) (tors : ∀ a, T a ^ m = 1)
    {l : List G} {c : Cube V} (q : ℕ) (hc : Good T l c) (grade : part (q+1) c = c)
    (closed : d T l c = 0) :
    ∃ w, Good T l w ∧ part q w = w ∧ d T l w = c := by
  obtain ⟨_,w,hw,e⟩ := decompose T m hm tors hc closed
  have z : c (base l) = 0 := (congrFun grade.symm _).trans (pos_base _ _ _)
  have e0 : constant l (0:V) = 0 := by funext; simp [constant]
  rw [z,e0,zero_add] at e
  refine ⟨part q w,part_good T hw q,part_id _ _,?_⟩
  rw [← grade_d,← e, grade]


def H0 (l : List G) : Submodule K (Cube V) where
  carrier := {c | Good T l c ∧ part 0 c = c ∧ d T l c = 0}
  zero_mem' := ⟨good_zero T l,part_zero 0,d_zero T l⟩
  add_mem' := by
    rintro c z ⟨hc,hc',dc⟩ ⟨hz,hz',dz⟩
    refine ⟨good_add T hc hz,?_,by rw [d_add,dc,dz,add_zero]⟩
    have p : part 0 (c+z) = part 0 c + part 0 z := by
      funext s
      by_cases h : s.count true = 0 <;> simp [part,h]
    rw [p,hc',hz']
  smul_mem' := by
    rintro a c ⟨hc,hc',dc⟩
    let f : Module.End K V := a • 1
    have hf : Compatible T f := fun g => (Commute.one_left _).smul_left a
    change Good T l (op f c) ∧ part 0 (op f c) = op f c ∧ d T l (op f c) = 0
    exact ⟨good_map T hf hc,by rw [part_op,hc'],by rw [d_map T hf,dc,op_zero]⟩

omit [CharZero K] in
theorem cocycle_zero {l : List G} (c : H0 T l) :
    c.val = constant l (c.val (base l)) :=
  c.property.2.1.symm.trans (at_zero T c.property.1)

/-- Evaluation at the empty subset is the linear isomorphism from
degree-zero cohomology to the simultaneous invariant space. -/
def evaluate {n : ℕ} (g : Fin n → G) (gen : Subgroup.closure (Set.range g) = ⊤)
    (m : ℕ) (hm : m ≠ 0) (tors : ∀ a, T a ^ m = 1) :
    H0 T (List.ofFn g) ≃ₗ[K] Crossing.fixed T where
  toFun c := ⟨c.val (base (List.ofFn g)),by
    rw [Crossing.fixed_generators T g gen,Submodule.mem_iInf]
    intro i
    apply LinearMap.mem_ker.mpr
    exact sub_eq_zero.mpr ((decompose T m hm tors c.property.1 c.property.2.2).1
      (g i) (List.mem_ofFn.mpr ⟨i,rfl⟩))⟩
  invFun v := ⟨constant _ v.val,by
    have h := const_good T (List.ofFn g) v.val
    refine ⟨h,?_,const_closed T _ _ (fun a _ => (Crossing.fixed_iff T _).mp v.property a)⟩
    rw [at_zero T h]
    simp [constant]⟩
  left_inv c := Subtype.ext (cocycle_zero T c).symm
  right_inv v := Subtype.ext (show constant _ v.val (base (List.ofFn g)) = v.val by
    simp [constant])
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {n : ℕ}

open Crossing

abbrev localAxes (n : ℕ) := List.ofFn (axis (n := n))

/-- On the standard punctured polydisc the complex for End₀(W) has H⁰ equal to the local
invariants and vanishing higher cohomology. A lift of the ambient representation
suffices. -/
theorem adjoint_model {Γ W : Type*} [Group Γ] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] [Nontrivial W] {σ : Γ →* Module.End K W}
    {ρ : Γ →* Module.End K V} (s : Summand σ ρ)
    (f : Loops n →* Γ) (h : ∀ i, Lift ρ (f (axis i))) :
    let R := (Adjoint.adj σ).comp f
    Nonempty (H0 R (localAxes n) ≃ₗ[K] fixed R) ∧
      ∀ q c, Good R (localAxes n) c → part (q+1) c = c → d R (localAxes n) c = 0 →
        ∃ w, Good R (localAxes n) w ∧ part q w = w ∧ d R (localAxes n) w = c := by
  obtain ⟨m,hm,_,_,_,triv,_⟩ := common_cover s f h
  let R := (Adjoint.adj σ).comp f
  have t (z : Loops n) : R z ^ m = 1 := by rw [← map_pow]; exact (triv z).2
  exact ⟨⟨evaluate R _ (generated n) m hm t⟩,fun q _ => exact_positive R m hm t q⟩

end LeanK6.PeriodMaps.ImageComplex
