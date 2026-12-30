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

public import LeanK6.ColoredSpheres.RelativeHomology.Ordered
public import LeanK6.ColoredSpheres.RibbonOperators.Nested
public import LeanK6.Rigidity.Cohomology.Geometry.MerBased
public import LeanK6.Rigidity.Cohomology.Geometry.Torus
public import LeanK6.Rigidity.Cohomology.Sphere.Aim

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-! # Colored lifts of disk braids and framed powers

The finite set of collision tests records both the lift of the uncolored
access path and the frame rotation on its moving block. Taking their powers
together with the coordinate rotations imposes the same relations as all
constant-frame conjugates of interval twists and the coordinate rotations.
-/

noncomputable section
namespace LeanK6.PeriodMaps.Sphere.LocalSystems
open LeanK6.ColoredSpheres.Braid DiskBraids
variable {α : Type*} (p : List α)

abbrev Interval (m : ℕ) := {q : Fin (m+1) × Fin (m+1) // q.1.val + q.2.val ≤ m}

abbrev Tests := (Disk p.length ⧸ colored p) × Interval p.length

theorem finite_tests : Finite (Tests p) := by infer_instance

def node (x : Tests p) : colored p :=
  ⟨x.1.out⁻¹ * twist p.length x.2.val.1 x.2.val.2 * x.1.out, by
    apply ordered_le
    simpa only [inv_inv] using (orderedNormal (m:=p.length)).conj_mem _ (twist_pure _ x.2.val.1 x.2.val.2) x.1.out⁻¹⟩

theorem node_mem (x : Tests p) : node p x ∈ turns p :=
  ⟨x.1.out,x.2.val.1,x.2.val.2,x.2.property,rfl⟩

theorem conjugate_node (t : colored p) (ht : t ∈ turns p) :
    ∃ (x : Tests p) (a : colored p), a * node p x * a⁻¹ = t := by
  obtain ⟨g,l,r,hr,he⟩ := ht
  let q : Disk p.length ⧸ colored p := ↑g
  have hq : (↑g : Disk p.length ⧸ colored p) = ↑q.out := q.out_eq.symm
  let j : Interval p.length :=
    ⟨(⟨l,by omega⟩,⟨r,by omega⟩),hr⟩
  refine ⟨(q,j),⟨g⁻¹*q.out,QuotientGroup.eq.mp hq⟩,?_⟩
  apply Subtype.ext
  change g⁻¹*q.out * (q.out⁻¹ * twist p.length l r * q.out) * (g⁻¹*q.out)⁻¹ = t.val
  simp only [he,mul_inv_rev,inv_inv,mul_assoc,mul_inv_cancel_left]

namespace Arithmetic.Curve.Arc
open LeanK6.PeriodMaps.Sphere.Geo PointCollisions
def scale : Scale := ⟨1/2,by norm_num,by norm_num⟩

variable {α : Type*} (w : List α) (m : ℕ)

def start (l t : ℕ) (f : Perm w.length) :=
  permute f (entry w.length l t scale.a)

end Arithmetic.Curve.Arc
end LeanK6.PeriodMaps.Sphere.LocalSystems

namespace LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts

open LeanK6.ColoredSpheres.Braid
open Atlas Atlas.Punctures Geo Geo.PointCollisions Geo.Latitude Geo.Latitude.Ramification
open LocalSystems.Arithmetic.Curve
open scoped unitInterval
set_option maxHeartbeats 620000
set_option maxRecDepth 4000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 100000

/-! Framed colored configurations in the affine plane. Relabel both coordinates
by the same color-preserving permutation. The map to the sphere compactification
and the middle-extension comparison are separate geometric inputs. -/

variable {α : Type*} (p : List α)

abbrev Frames (n : ℕ) := Fin n → Needle
abbrev Ordered (n : ℕ) := Conf n × Frames n
abbrev startPoint (n : ℕ) : Ordered n := (Geo.origin n, Torus.base (Fin n))

def relabel {n : ℕ} (perm : Perm n) : Ordered n ≃ₜ Ordered n where
  toFun z := (permute perm z.1, z.2 ∘ perm)
  invFun z := (permute perm.symm z.1, z.2 ∘ perm.symm)
  left_inv z := Prod.ext ((permute perm).left_inv z.1) (by funext i; simp)
  right_inv z := Prod.ext ((permute perm).right_inv z.1) (by funext i; simp)
  continuous_toFun := ((permute perm).continuous.comp continuous_fst).prodMk
    (continuous_pi fun i => (continuous_apply (perm i)).comp continuous_snd)
  continuous_invFun := ((permute perm).symm.continuous.comp continuous_fst).prodMk
    (continuous_pi fun i => (continuous_apply (perm.symm i)).comp continuous_snd)

def same : Setoid (Ordered p.length) where
  r z w := ∃ perm : young p.get, relabel perm.val z = w
  iseqv := {
    refl := fun _ => ⟨1, rfl⟩
    symm := by
      rintro z _ ⟨perm, rfl⟩
      exact ⟨perm⁻¹, (relabel perm.val).left_inv z⟩
    trans := by
      rintro z _ _ ⟨perm, rfl⟩ ⟨other, rfl⟩
      exact ⟨perm * other, rfl⟩ }

abbrev Space := Quotient (same p)
def projectFramed : Ordered p.length → Space p := Quotient.mk _
abbrev Γ := FundamentalGroup (Space p) (projectFramed p (startPoint p.length))

theorem orbitMap : Topology.IsQuotientMap (projectFramed p) :=
  isQuotientMap_quotient_mk'

theorem orbitEq (z w : Ordered p.length) :
    projectFramed p z = projectFramed p w ↔ ∃ perm : young p.get, relabel perm.val z = w :=
  ⟨fun h => Quotient.exact (s := same p) h, fun h => Quotient.sound (s := same p) h⟩

def deck : Deck (projectFramed p) (young p.get) where
  onto := (orbitMap p).surjective
  cont := (orbitMap p).continuous
  op := by
    intro U hU
    rw [← (orbitMap p).isOpen_preimage]
    have h : projectFramed p ⁻¹' (projectFramed p '' U) =
        ⋃ perm : young p.get, relabel perm.val '' U := by
      ext y
      rw [Set.mem_iUnion]
      constructor
      · rintro ⟨x, hx, hxy⟩
        obtain ⟨perm, hperm⟩ := (orbitEq p x y).mp hxy
        exact ⟨perm, x, hx, hperm⟩
      · rintro ⟨perm, x, hx, hxy⟩
        exact ⟨x, hx, (orbitEq p x y).mpr ⟨perm, hxy⟩⟩
    rw [h]
    exact isOpen_iUnion fun perm => (relabel perm.val).isOpenMap U hU
  move perm := relabel perm.val
  mul _ _ _ := rfl
  one _ := rfl
  free perm z h := Subtype.ext (permute_free perm.val z.1 (congrArg Prod.fst h))
  orbit := orbitEq p

/-- Constant tangent frames give the disk-braid section. -/
def constantFrames : Configuration p → Space p :=
  Quotient.lift (fun z => projectFramed p (z, Torus.base _)) (by
    intro z w h
    obtain ⟨perm, rfl⟩ := (show ∃ perm : young p.get, permute perm.val z = w from h)
    exact (orbitEq p _ _).mpr ⟨perm, rfl⟩)

theorem constantFrames_cont : Continuous (constantFrames p) :=
  (project_quot (young p.get)).continuous_iff.mpr
    ((deck p).cont.comp (continuous_id.prodMk continuous_const))

def braid : DiskBraids.colored p →* Γ p :=
  (push (constantFrames_cont p) (Geo.base p)).comp (artin p).symm.toMonoidHom

abbrev OrderedLoops (n : ℕ) := FundamentalGroup (Conf n) (Geo.origin n)
abbrev FrameLoops (n : ℕ) := FundamentalGroup (Frames n) (Torus.base (Fin n))

def upstairs : OrderedLoops p.length × FrameLoops p.length →* Γ p :=
  (push (deck p).cont (startPoint p.length)).comp
    (PathClasses.prod (Geo.origin p.length) (Torus.base (Fin p.length))).toMonoidHom

theorem upstairs_injective : Function.Injective (upstairs p) :=
  (push_injective (deck p).covering _).comp (PathClasses.prod _ _).injective

theorem upstairs_braid (a : OrderedLoops p.length) :
    upstairs p (a, 1) = braid p (artin p (push (ccont p) (Geo.origin p.length) a)) := by
  change _ = push (constantFrames_cont p) (Geo.base p)
    ((artin p).symm (artin p (push (ccont p) (Geo.origin p.length) a)))
  rw [MulEquiv.symm_apply_apply]
  obtain ⟨q, rfl⟩ := PathClasses.onto a
  rfl

def wind : Torus.Wind (Fin p.length) →* Γ p :=
  (upstairs p).comp ((MonoidHom.inr _ _).comp (Torus.group _).toMonoidHom)

def mark (i : Fin p.length) : Γ p := wind p (Torus.axis i)

theorem wind_injective : Function.Injective (wind p) := by
  intro u v h
  have e := upstairs_injective p (show upstairs p (1, Torus.group _ u) =
      upstairs p (1, Torus.group _ v) from h)
  exact (Torus.group _).injective (congrArg Prod.snd e)

theorem mark_pow_ne_one (i : Fin p.length) (m : ℕ) (hm : m ≠ 0) : mark p i ^ m ≠ 1 := by
  intro h
  rw [mark, ← map_pow, ← map_one (wind p)] at h
  have b := congrArg Multiplicative.toAdd (congrFun (wind_injective p h) i)
  simp [Torus.axis, toAdd_pow, hm] at b

theorem mark_ne_one (i : Fin p.length) : mark p i ≠ 1 := by
  simpa only [pow_one] using mark_pow_ne_one p i 1 one_ne_zero

def corrected (t : DiskBraids.colored p) (z : Torus.Wind (Fin p.length)) : Γ p :=
  braid p t * (wind p z)⁻¹

/-- The clockwise convention for collision paths gives an inverse frame
turn on a singleton, even though the one-strand Artin word is empty. -/
theorem singleton (i : Fin p.length) :
    corrected p (DiskBraids.cut p i.val 1) (Torus.axis i) = (mark p i)⁻¹ ∧
    corrected p (DiskBraids.cut p i.val 1) (Torus.axis i) ≠ 1 := by
  have e : DiskBraids.cut p i.val 1 = 1 := by
    apply Subtype.ext
    simp [DiskBraids.cut, DiskBraids.twist, DiskBraids.under, DiskBraids.over]
  rw [e, corrected, map_one, one_mul]
  exact ⟨rfl, inv_ne_one.mpr (mark_ne_one p i)⟩

def fiber : Frames p.length → Space p :=
  fun v => projectFramed p (Geo.origin p.length, v)

theorem fiber_cont : Continuous (fiber p) :=
  (deck p).cont.comp (continuous_const.prodMk continuous_id)

theorem fiber_wind (v : Torus.Wind (Fin p.length)) :
    push (fiber_cont p) (Torus.base _) (Torus.group _ v) = wind p v := by
  change _ = upstairs p (1, Torus.group _ v)
  obtain ⟨b, hb⟩ := PathClasses.onto (Torus.group _ v)
  rw [← hb]
  rfl

abbrev basepoint := projectFramed p (startPoint p.length)

/-!
Calibrate the sign of the square in the rational collision curve. Its reverse is the
path used in the Artin holonomy convention.
-/

def asFrame (z : Band) : Needle := ⟨z.val, z.property.2.2⟩

theorem asFrame_cont : Continuous asFrame := continuous_subtype_val.subtype_mk _

def lead : Path one.upper (asFrame Arc.scale.a) where
  toFun u := ⟨⟨u.val / 2, 1 - u.val / 2⟩, by
    intro h
    have e : 1 - u.val / 2 = 0 := congrArg Complex.im h
    linarith [u.property.2]⟩
  source' := Subtype.ext (Complex.ext (by norm_num [Slits.upper]) (by norm_num [Slits.upper]))
  target' := Subtype.ext (Complex.ext (by norm_num [asFrame, Scale.a, Arc.scale])
    (by norm_num [asFrame, Scale.a, Arc.scale]))
  continuous_toFun := by apply Continuous.subtype_mk; apply Scale.planar <;> fun_prop

theorem square_rotation :
    around lead (Arc.scale.square.symm.map asFrame_cont) = rotation⁻¹ := by
  let D := one.charts (fun i => i.elim (1 : Multiplicative ℤ)
    (fun _ => Multiplicative.ofAdd 1))
  have hN : D.T (Arc.scale.north.map asFrame_cont) = 1 := by
    rw [D.in_chart _ none (fun _ => Or.inl Arc.scale.pos.ne')]
    norm_num [D, Charts.val, Slits.charts, asFrame, Scale.a, Scale.b, Arc.scale]
  have hW : D.T (Arc.scale.west.map asFrame_cont) = (Multiplicative.ofAdd (1:ℤ))⁻¹ := by
    rw [D.in_chart (Arc.scale.west.map asFrame_cont) (some ()) (fun _ => Or.inr (neg_lt_zero.mpr Arc.scale.pos))]
    norm_num [D, Charts.val, Slits.charts, asFrame, Scale.b, Scale.c, Arc.scale]
  have hS : D.T (Arc.scale.south.map asFrame_cont) = 1 := by
    rw [D.in_chart _ none (fun _ => Or.inl (neg_ne_zero.mpr Arc.scale.pos.ne'))]
    norm_num [D, Charts.val, Slits.charts, asFrame, Scale.c, Scale.d, Arc.scale]
  have hE : D.T (Arc.scale.east.map asFrame_cont) = 1 := by
    rw [D.in_chart (Arc.scale.east.map asFrame_cont) none (fun _ => Or.inr Arc.scale.pos)]
    norm_num [D, Charts.val, Slits.charts, asFrame, Scale.d, Scale.a, Arc.scale]
  apply degree.injective
  rw [map_inv, degree_rotation]
  change D.holonomy _ (around lead (Arc.scale.square.symm.map asFrame_cont)) = _
  rw [around, Charts.holonomy_loop, Charts.read_trans, Charts.read_trans,
    Charts.read_symm, ← Path.map_symm, Charts.read_symm, Scale.square,
    Path.map_trans, Path.map_trans, Path.map_trans, Charts.read_trans,
    Charts.read_trans, Charts.read_trans, hN, hW, hS, hE]
  simp [mul_comm]

/-- Ordered access to the collision chosen for a finite monodromy test. The
labels determine exactly which frame coordinates move. -/
abbrev leftEnd (x : LocalSystems.Tests p) := x.2.val.1.val
abbrev width (x : LocalSystems.Tests p) := x.2.val.2.val

structure Access (x : LocalSystems.Tests p) where
  labels : Perm p.length
  path : Path (Geo.origin p.length) (Arc.start p (leftEnd p x) (width p x) labels)
  read : (Sheet.atlas p.length).T (path.map (Geo.full p.length).cont) = x.1.out⁻¹

def route (x : LocalSystems.Tests p) : Access p x := by
  let z := entry p.length (leftEnd p x) (width p x) Arc.scale.a
  let h := lift_to z x.1.out
  exact ⟨h.choose, h.choose_spec.choose, h.choose_spec.choose_spec⟩

variable (x : LocalSystems.Tests p)

def points (z : Band) : Conf p.length :=
  permute (route p x).labels (entry p.length (leftEnd p x) (width p x) z)

theorem points_cont : Continuous (points p x) :=
  (permute (route p x).labels).continuous.comp (entry_cont _ _ _)

def core : OrderedLoops p.length :=
  around (route p x).path (Arc.scale.square.symm.map (points_cont p x))

theorem push_around {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {y y' : Y} {f : Y → Z} (hf : Continuous f) (a : Path y y') (b : Path y' y') :
    push hf y (around a b) = around (a.map hf) (b.map hf) := by
  rw [around, push_loop, Path.map_trans, Path.map_trans, ← Path.map_symm]
  rfl

theorem core_node :
    artin p (push (ccont p) (Geo.origin p.length) (core p x)) = LocalSystems.node p x := by
  apply Subtype.ext
  rw [core, push_around, around_read]
  dsimp only
  have e := same_transport
    (((Arc.scale.square.symm.map (points_cont p x)).map (ccont p)).map
      (forget_cont (young p.get)))
    (Arc.scale.square.symm.map (image_cont p.length (leftEnd p x) (width p x)))
    (fun u => Geo.q_permute (route p x).labels _)
  rw [e, ← Path.map_symm, Charts.read_symm, inv_inv, PointCollisions.trace Arc.scale x.2.property]
  have h := (route p x).read
  change (Sheet.atlas p.length).T
    (((route p x).path.map (ccont p)).map (forget_cont (young p.get))) = _ at h
  rw [h, inv_inv]
  rfl

theorem core_upstairs :
    upstairs p (core p x, 1) = braid p (LocalSystems.node p x) := by
  rw [upstairs_braid, core_node]

def block (z : Needle) : Frames p.length :=
  fun i => if inside (leftEnd p x) (width p x) ((route p x).labels i) then z else one.upper

def winding : Torus.Wind (Fin p.length) :=
  fun i => if inside (leftEnd p x) (width p x) ((route p x).labels i)
    then Multiplicative.ofAdd 1 else 1

theorem block_cont : Continuous (block p x) := by
  apply continuous_pi
  intro i
  unfold block
  split <;> fun_prop

theorem block_base : block p x one.upper = Torus.base _ := by
  funext i
  simp [block, Torus.base]

theorem block_rotation :
    aim (block_cont p x) (block_base p x) rotation =
      Torus.group (Fin p.length) (winding p x) := by
  obtain ⟨q, hq⟩ := PathClasses.onto rotation
  let b (i : Fin p.length) : Path one.upper one.upper :=
    if inside (leftEnd p x) (width p x) ((route p x).labels i) then q else Path.refl _
  have h : (fun i => degree.symm (winding p x i)) = fun i => PathClasses.loop (b i) := by
    funext i
    simp only [winding, b]
    split
    · rw [hq, ← degree_rotation, MulEquiv.symm_apply_apply]
    · rw [map_one, PathClasses.refl]
  change _ = PathClasses.pi (Y := fun _ : Fin p.length => Needle) (Torus.base _)
    (fun i => degree.symm (winding p x i))
  rw [h, PathClasses.pi_loop, ← hq, aim_loop]
  congr 1
  apply Path.ext
  funext u i
  change block p x (q u) i = b i u
  unfold block b
  split <;> rfl

def framedEntry (z : Band) : Ordered p.length :=
  (points p x z, block p x (asFrame z))

theorem framedEntry_cont : Continuous (framedEntry p x) :=
  (points_cont p x).prodMk ((block_cont p x).comp asFrame_cont)

def frameLead : Path (Torus.base (Fin p.length)) (block p x (asFrame Arc.scale.a)) :=
  (lead.map (block_cont p x)).cast (block_base p x).symm rfl

def approach : Path (startPoint p.length) (framedEntry p x Arc.scale.a) :=
  (route p x).path.prod (frameLead p x)

theorem around_prod {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {y y' : Y} {z z' : Z} (a : Path y y') (b : Path z z')
    (u : Path y' y') (v : Path z' z') :
    around (a.prod b) (u.prod v) = PathClasses.prod y z (around a u, around b v) := by
  rw [around, around, around, PathClasses.prod_loop]
  congr 1
  apply Path.ext
  funext s
  change _ = (((a.trans u).trans a.symm) s, ((b.trans v).trans b.symm) s)
  simp only [Path.trans_apply]
  split
  · split <;> rfl
  · rfl

theorem frame_around :
    around (frameLead p x) ((Arc.scale.square.symm.map asFrame_cont).map (block_cont p x)) =
      (Torus.group _ (winding p x))⁻¹ := by
  rw [← block_rotation, ← map_inv, ← square_rotation, around, around, aim_loop,
    Path.map_trans, Path.map_trans, ← Path.map_symm]
  rfl

def nodeLift : Γ p := corrected p (LocalSystems.node p x) (winding p x)

/-- Compute the framed image in the framed group before taking powers. The factor is the
inverse simultaneous rotation of the moving labels. -/
theorem framed_image :
    push (deck p).cont (startPoint p.length)
        (around (approach p x) (Arc.scale.square.symm.map (framedEntry_cont p x))) =
      nodeLift p x := by
  have e : Arc.scale.square.symm.map (framedEntry_cont p x) =
      (Arc.scale.square.symm.map (points_cont p x)).prod
        ((Arc.scale.square.symm.map asFrame_cont).map (block_cont p x)) := rfl
  rw [e, approach, around_prod, frame_around]
  change upstairs p (core p x, (Torus.group _ (winding p x))⁻¹) = _
  rw [nodeLift, corrected, ← core_upstairs]
  change _ = upstairs p (core p x, 1) * (upstairs p (1, Torus.group _ (winding p x)))⁻¹
  rw [← map_inv (upstairs p), ← map_mul (upstairs p)]
  simp

/-! Rotations and the finite framed tests generate precisely the same
power relations as rotations and *all* constant-frame Artin twists. -/

def tested : Set (Γ p) := Set.range (nodeLift p) ∪ Set.range (mark p)

def allTurns : Set (Γ p) :=
  (braid p '' LeanK6.ColoredSpheres.Braid.DiskBraids.turns p) ∪ Set.range (mark p)

theorem core_commutes (z : Torus.Wind (Fin p.length)) :
    Commute (braid p (LocalSystems.node p x)) (wind p z) := by
  rw [← core_upstairs]
  have h : Commute (core p x, (1 : FrameLoops p.length))
      ((1 : OrderedLoops p.length), Torus.group _ z) := by
    show _ * _ = _ * _
    simp
  exact h.map (upstairs p)

variable (r : ℕ)

theorem wind_power {N : Subgroup (Γ p)} (hm : ∀ i, mark p i ^ r ∈ N)
    (z : Torus.Wind (Fin p.length)) : wind p z ^ r ∈ N := by
  have hz : z ∈ Subgroup.closure (Set.range (Torus.axis (J := Fin p.length))) := by
    rw [Torus.generated]
    trivial
  induction hz using Subgroup.closure_induction with
  | mem _ h => obtain ⟨i, rfl⟩ := h; exact hm i
  | one => simp
  | mul u v _ _ hu hv =>
    rw [← map_pow, mul_pow, map_mul, map_pow, map_pow]
    exact N.mul_mem hu hv
  | inv u _ hu =>
    rw [map_inv, inv_pow]
    exact N.inv_mem hu

theorem node_power :
    nodeLift p x ^ r = braid p (LocalSystems.node p x) ^ r * (wind p (winding p x) ^ r)⁻¹ := by
  rw [nodeLift, corrected, (core_commutes p x _).inv_right.mul_pow, inv_pow]

theorem same_relations :
    OrderedPowers.colored (tested p) r = OrderedPowers.colored (allTurns p) r := by
  apply le_antisymm
  · let N := OrderedPowers.colored (allTurns p) r
    have hm (i) : mark p i ^ r ∈ N :=
      OrderedPowers.relation _ _ (Or.inr (Set.mem_range_self i))
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨g, (⟨k, rfl⟩ | ⟨i, rfl⟩), rfl⟩
    · change nodeLift p k ^ r ∈ N
      rw [node_power]
      exact N.mul_mem (OrderedPowers.relation (allTurns p) r
        (Or.inl ⟨_, LocalSystems.node_mem p k, rfl⟩)) (N.inv_mem (wind_power p r hm _))
    · exact hm i
  · let N := OrderedPowers.colored (tested p) r
    have hm (i) : mark p i ^ r ∈ N :=
      OrderedPowers.relation _ _ (Or.inr (Set.mem_range_self i))
    have hn (k) : braid p (LocalSystems.node p k) ^ r ∈ N := by
      have h : nodeLift p k ^ r ∈ N :=
        OrderedPowers.relation _ _ (Or.inl (Set.mem_range_self k))
      rw [node_power] at h
      simpa only [inv_mul_cancel_right] using N.mul_mem h (wind_power p r hm (winding p k))
    apply Subgroup.normalClosure_le_normal
    rintro _ ⟨g, (⟨t, ht, rfl⟩ | ⟨i, rfl⟩), rfl⟩
    · obtain ⟨k, a, rfl⟩ := LocalSystems.conjugate_node p t ht
      rw [map_mul, map_mul, map_inv]
      change (MulAut.conj (braid p a) (braid p (LocalSystems.node p k))) ^ r ∈ N
      rw [← map_pow]
      exact (inferInstance : N.Normal).conj_mem _ (hn k) (braid p a)
    · exact hm i

end LeanK6.PeriodMaps.Sphere.ColoredDisk.FramedLifts
end
