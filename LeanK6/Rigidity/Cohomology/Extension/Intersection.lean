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

public import LeanK6.Rigidity.Cohomology.Extension.InitialLinear
public import LeanK6.Rigidity.Cohomology.Geometry.SNCMeridians

@[expose] public section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/-!
§4.6, line 824. The unshifted Deligne step in complex codimension |J|
is the smart truncation of the punctured flabby resolution. Only the
normal-crossing directions contribute to the cutoff.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open LocalCochains Metric
open scoped Classical
set_option maxHeartbeats 820000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 165000
set_option linter.unusedSectionVars false
variable (J:Type) [Fintype J] [Nonempty J] (r:ℕ) [NeZero r]
  (F:Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V:Type*} [AddCommGroup V] [Module ℂ V]
variable {I:Type*} (D:Atlas.Charts (Poly J true × F) (V≃ₗ[ℂ]V) I)
open LocalCochains
open Set

variable (x:Poly J true × F) (T:Gauge D (tangentPower J r) x)

abbrev restrictDegree {A B:Set (Poly J false × F)} (h:A⊆B) (n:ℕ) :
    localDegree J r F D x T B n →ₗ[ℂ] localDegree J r F D x T A n:=
  cut (ambientRotation J r) (tangentRep J r D x T)
    (Set.preimage_mono (f:=powerBox J r F) h) (n+1)

section
variable {A B C:Set (Poly J false × F)} {n:ℕ}

theorem natural_degree (h:A⊆B) (a:localDegree J r F D x T B n) :
    diff J r F D x T A n (restrictDegree J r F D x T h n a)=
      restrictDegree J r F D x T h (n+1) (diff J r F D x T B n a):=
  natural _ _ _ _

theorem trans_degree (h:A⊆B) (k:B⊆C) (a:localDegree J r F D x T C n) :
    restrictDegree J r F D x T h n (restrictDegree J r F D x T k n a)=
      restrictDegree J r F D x T (h.trans k) n a:=
  LocalCochains.trans _ _ _ _ _

theorem complex_degree (a:localDegree J r F D x T A n):
    diff J r F D x T _ _ (diff J r F D x T A n a)=0:=
  LocalCochains.complex _ _ a

end

def truncation (O:Set (Poly J false × F)) (n:ℕ):
    Submodule ℂ (localDegree J r F D x T (O \ center J F) n) where
  carrier:={a | (Fintype.card J ≤ n+1 → diff J r F D x T _ n a=0) ∧
      (Fintype.card J ≤ n → a=0)}
  zero_mem':=⟨fun _=>map_zero _,fun _=>rfl⟩
  add_mem':=by
    intro a b h k
    exact ⟨fun w=>by rw [map_add,h.1 w,k.1 w,add_zero],
      fun w=>by rw [h.2 w,k.2 w,add_zero]⟩
  smul_mem':=by
    intro c a h
    exact ⟨fun w=>by rw [map_smul,h.1 w,smul_zero],
      fun w=>by rw [h.2 w,smul_zero]⟩

def truncDiff (O:Set (Poly J false × F)) (n:ℕ):
    ↥(truncation J r F D x T O n) →ₗ[ℂ] ↥(truncation J r F D x T O (n+1)):=
  ((diff J r F D x T _ n).comp (truncation J r F D x T O n).subtype).codRestrict _
    (fun a=>⟨fun _=>complex_degree J r F D x T a.val,fun h=>a.property.1 h⟩)

theorem truncComplex {O:Set (Poly J false × F)} {n:ℕ}
    (a:truncation J r F D x T O n):
    truncDiff J r F D x T O _ (truncDiff J r F D x T O n a)=0:=
  Subtype.ext (complex_degree J r F D x T a.val)

abbrev side {A B:Set (Poly J false × F)} (h:A⊆B) :
    A \ center J F ⊆ B \ center J F:=fun _ hv=>⟨h hv.1,hv.2⟩

def truncRestrict {A B:Set (Poly J false × F)} (h:A⊆B) (n:ℕ) :
    ↥(truncation J r F D x T B n) →ₗ[ℂ] ↥(truncation J r F D x T A n):=
  ((restrictDegree J r F D x T (side J F h) n).comp
    (truncation J r F D x T B n).subtype).codRestrict _ (by
    intro a
    change _ ∈ truncation J r F D x T A n
    constructor
    · intro w
      change diff J r F D x T _ _ (restrictDegree J r F D x T (side J F h) n a.val)=0
      rw [natural_degree,a.property.1 w,map_zero]
    · intro w
      change restrictDegree J r F D x T (side J F h) n a.val=0
      rw [a.property.2 w,map_zero])

theorem trunc_natural {A B:Set (Poly J false × F)} (h:A⊆B) {n:ℕ}
    (a:truncation J r F D x T B n):
    truncDiff J r F D x T A n (truncRestrict J r F D x T h n a)=
      truncRestrict J r F D x T h (n+1) (truncDiff J r F D x T B n a):=
  Subtype.ext (natural_degree J r F D x T (side J F h) a.val)

theorem trunc_exact {O:Set (Poly J false × F)} (o:IsOpen O)
    (y:Poly J false × F) (k:y∈O∩center J F):
    ∃W:Set (Poly J false × F),IsOpen W ∧ y∈W ∧ W⊆O ∧
      ∀n:ℕ,∀a:truncation J r F D x T W (n+1),truncDiff J r F D x T _ _ a=0 →
        ∃b:truncation J r F D x T W n,truncDiff J r F D x T _ _ b=a:=by
  obtain ⟨W,w,yw,h,c⟩:=local_cutoff J r F (tangentRep J r D x T) O o y k
  refine ⟨W,w,yw,h,?_⟩
  intro n a z
  by_cases b:Fintype.card J≤n+1
  · exact ⟨0,(map_zero _).trans (Subtype.ext (a.property.2 b)).symm⟩
  have vz:diff J r F D x T (W\center J F) (n+1) a.val=0:=congrArg Subtype.val z
  obtain ⟨u,hu⟩:=(c (n+1) (Nat.succ_pos n) (lt_of_not_ge b) a.val).mp vz
  exact ⟨⟨u,fun j=>False.elim (b j),fun j=>False.elim (b (Nat.le_succ_of_le j))⟩,
    Subtype.ext hu⟩

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open LocalCochains Metric
open scoped Classical
set_option maxHeartbeats 820000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 165000
set_option linter.unusedSectionVars false
variable (J:Type) [Fintype J] [Nonempty J] (r:ℕ) [NeZero r]
  (F:Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V:Type*} [AddCommGroup V] [Module ℂ V]
variable {I:Type*} (D:Atlas.Charts (Poly J true × F) (V≃ₗ[ℂ]V) I)
open LocalCochains
open Set

variable (x:Poly J true × F) (T:Gauge D (tangentPower J r) x)

def cross (O:Set (Poly J false × F)):
    LinearMap.ker (diff J r F D x T O 0) →ₗ[ℂ]
      LinearMap.ker (truncDiff J r F D x T O 0):=by
  let l:=restrictDegree J r F D x T (A:=O\center J F) (B:=O) Set.diff_subset 0
  have d (a:LinearMap.ker (diff J r F D x T O 0)):
      diff J r F D x T (O\center J F) 0 (l a.val)=0:=by
    dsimp only [l]
    rw [natural_degree,show diff J r F D x T O 0 a.val=0 from a.property,map_zero]
  let m:LinearMap.ker (diff J r F D x T O 0)→ₗ[ℂ] ↥(truncation J r F D x T O 0):=
    (l.comp (LinearMap.ker _).subtype).codRestrict _
      (fun a=>⟨fun _=>d a,fun h=>False.elim (not_le.mpr Fintype.card_pos h)⟩)
  exact m.codRestrict _ (fun a=>LinearMap.mem_ker.mpr (Subtype.ext (d a)))

theorem cross_bijective (O:Set (Poly J false × F)) (op:IsOpen O):
    Function.Bijective (cross J r F D x T O):=by
  constructor
  · intro a b eq
    exact (retains J r F D x T O op (cross J r F D x T O a).val.val
      (congrArg Subtype.val (LinearMap.mem_ker.mp (cross J r F D x T O a).property))).unique
        (y₁:=a) (y₂:=b) rfl (congrArg (fun z=>z.val.val) eq.symm)
  intro a
  obtain ⟨b,hb,_⟩:=retains J r F D x T O op a.val.val
    (congrArg Subtype.val (LinearMap.mem_ker.mp a.property))
  exact ⟨b,Subtype.ext (Subtype.ext hb)⟩

def deligneInitial (O:Set (Poly J false × F)) (op:IsOpen O):
    ↥(directSpace J F D O) ≃ₗ[ℂ] LinearMap.ker (truncDiff J r F D x T O 0):=
  (directLinear J r F D x T O op).trans
    (LinearEquiv.ofBijective _ (cross_bijective J r F D x T O op))

theorem deligneInitial_natural {A B:Set (Poly J false × F)} (a:IsOpen A)
    (b:IsOpen B) (h:A⊆B) (s:directSpace J F D B):
    truncRestrict J r F D x T h 0 (deligneInitial J r F D x T B b s).val =
      (deligneInitial J r F D x T A a (tangentRestrictFlat J D h s)).val:=by
  apply Subtype.ext
  change restrictDegree J r F D x T (side J F h) 0
    (restrictDegree J r F D x T (Set.diff_subset (s:=B) (t:=center J F)) 0
      (initial J r F D x T B b s).val)=
    restrictDegree J r F D x T (Set.diff_subset (s:=A) (t:=center J F)) 0
      (initial J r F D x T A a (tangentRestrictFlat J D h s)).val
  have q:restrictDegree J r F D x T h 0 (initial J r F D x T B b s).val=
      (initial J r F D x T A a (tangentRestrictFlat J D h s)).val:=
    initial_natural J r F D x T b a h s
  rw [←q,trans_degree,trans_degree]

theorem stalk_positive (O:Set (Poly J false × F)) (op:IsOpen O)
    (y:Poly J false × F) (ho:y∈O) (n:ℕ)
    (a:truncation J r F D x T O (n+1)) (z:truncDiff J r F D x T O (n+1) a=0):
    ∃U:Set (Poly J false × F),IsOpen U ∧ y∈U ∧ ∃h:U⊆O,∃b:truncation J r F D x T U n,
      truncDiff J r F D x T U n b=truncRestrict J r F D x T h (n+1) a:=by
  by_cases cen:y∈center J F
  · obtain ⟨U,u,yu,h,ac⟩:=trunc_exact J r F D x T op y ⟨ho,cen⟩
    refine ⟨U,u,yu,h,ac n _ ?_⟩
    rw [trunc_natural,z,map_zero]
  by_cases d:Fintype.card J≤n+1
  · have e:a=0:=Subtype.ext (a.property.2 d)
    exact ⟨O,op,ho,Set.Subset.rfl,0,by rw [e,map_zero,map_zero]⟩
  have az:diff J r F D x T (O\center J F) (n+1) a.val=0:=congrArg Subtype.val z
  obtain ⟨W,w,yw,h,c,u⟩:=(quotient_model J r F).resolved (tangentRep J r D x T)
    (O\center J F) (op.sdiff (core_closed J F)) ⟨ho,cen⟩ a.val az
  let k:W⊆O:=h.trans Set.diff_subset
  refine ⟨W,w,yw,k,⟨restrictDegree J r F D x T
      (Set.diff_subset (s:=W) (t:=center J F)) n c,fun j=>False.elim (d j),
      fun j=>False.elim (d (Nat.le_succ_of_le j))⟩,?_⟩
  apply Subtype.ext
  have v:diff J r F D x T W n c=restrictDegree J r F D x T h (n+1) a.val:=u
  change diff J r F D x T (W\center J F) n (restrictDegree J r F D x T
    (Set.diff_subset (s:=W) (t:=center J F)) n c)=
    restrictDegree J r F D x T (side J F k) (n+1) a.val
  rw [natural_degree,v,trans_degree]

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open LocalCochains Metric
open scoped Classical
set_option maxHeartbeats 820000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 165000
set_option linter.unusedSectionVars false
variable (J:Type) [Fintype J] [Nonempty J] (r:ℕ) [NeZero r]
  (F:Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V:Type*} [AddCommGroup V] [Module ℂ V]
variable {I:Type*} (D:Atlas.Charts (Poly J true × F) (V≃ₗ[ℂ]V) I)
open LocalCochains
open Set

variable (x:Poly J true × F) (T:Gauge D (tangentPower J r) x)

private theorem pull_sheaf {X Y V:Type*} [AddCommGroup V] [Module ℂ V]
    {Γ:Type*} [Group Γ] [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [TopologicalSpace Y] [Fintype Γ]
    (e:Rotation Γ X) (ρ:Γ→*(V≃ₗ[ℂ]V)) (q:X→Y) (qc:Continuous q) (w:∀S:Set Y,Stable e (q ⁻¹' S))
    {L:Type*} {O:Set Y} {n:ℕ} (A:L→Set Y)
    (cov:O=⋃i,A i) (sub:∀i,A i⊆O) (op:∀i,IsOpen (A i))
    (a:∀i,Layer e ρ (q ⁻¹' A i) (n+1))
    (h:∀i j,cut e ρ (Set.preimage_mono (f:=q)
      (Set.inter_subset_left (s:=A i) (t:=A j))) (n+1) (a i)=
      cut e ρ (Set.preimage_mono Set.inter_subset_right) _ (a j)):
    ∃!b:Layer e ρ (q ⁻¹' O) (n+1),∀i,cut e ρ (Set.preimage_mono (sub i)) _ b=a i:=by
  have hq:q ⁻¹' O=⋃i, q ⁻¹' (A i):=by rw [cov,Set.preimage_iUnion]
  letI : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  exact sheaf e ρ (n:=n) (fun i=>q ⁻¹' A i) hq (fun i=>Set.preimage_mono (sub i))
    (fun i=>(op i).preimage qc) (fun i=>w (A i)) a h

theorem degree_self {O:Set (Poly J false × F)} {n:ℕ} (a:localDegree J r F D x T O n):
    restrictDegree J r F D x T Set.Subset.rfl n a=a:=by
  obtain ⟨b,rfl⟩:=enough (ambientRotation J r) (tangentRep J r D x T) _ _ a
  rfl

theorem degree_flabby {O U:Set (Poly J false × F)} (h:U⊆O) (n:ℕ):
    Function.Surjective (restrictDegree J r F D x T h n):=flabby _ _ _ _

theorem degree_local {O:Set (Poly J false × F)} (op:IsOpen O)
    {y:Poly J false × F} (hy:y∈O) {n:ℕ} (a:localDegree J r F D x T O (n+1))
    (z:diff J r F D x T O _ a=0):
    ∃W:Set (Poly J false × F), IsOpen W ∧ y∈W ∧ ∃h:W⊆O,∃b:localDegree J r F D x T W n,
      diff J r F D x T W n b=restrictDegree J r F D x T h (n+1) a:=
  (quotient_model J r F).resolved (tangentRep J r D x T) O op hy a z

section
variable {L:Type*} {O:Set (Poly J false × F)} (A:L→Set (Poly J false × F))
  (cov:O=⋃i,A i) (sub:∀i,A i⊆O) (op:∀i,IsOpen (A i)) {n:ℕ}

include cov in
theorem degree_separated (a b:localDegree J r F D x T O n)
    (h:∀i,restrictDegree J r F D x T (sub i) n a=restrictDegree J r F D x T (sub i) n b):
    a=b:=by
  let q:=powerBox J r F
  have hq:q ⁻¹' O=⋃i, q ⁻¹' (A i):=by rw [cov,Set.preimage_iUnion]
  exact localize (ambientRotation J r) (tangentRep J r D x T) _ hq
    (fun i=>Set.preimage_mono (sub i)) a b h

include cov op in
theorem degree_sheaf (a:∀i,localDegree J r F D x T (A i) n)
    (h:∀i j,restrictDegree J r F D x T (Set.inter_subset_left (s:=A i) (t:=A j)) n (a i)=
      restrictDegree J r F D x T Set.inter_subset_right n (a j)):
    ∃!b:localDegree J r F D x T O n,∀i,restrictDegree J r F D x T (sub i) n b=a i:=by
  exact pull_sheaf (ambientRotation J r) (tangentRep J r D x T) (powerBox J r F)
    (quotient_model J r F).cont (quotient_model J r F).anchor (n:=n) A cov sub op a h

include cov op in
theorem trunc_sheaf (a:∀i,truncation J r F D x T (A i) n)
    (h:∀i j,truncRestrict J r F D x T (Set.inter_subset_left (s:=A i) (t:=A j)) n (a i)=
      truncRestrict J r F D x T Set.inter_subset_right n (a j)):
    ∃!b:truncation J r F D x T O n,∀i,truncRestrict J r F D x T (sub i) n b=a i:=by
  let B:=fun i=>A i\center J F
  have cov':O\center J F=⋃i,B i:=by rw [cov,Set.iUnion_diff]
  let sub':=fun i=>side J F (sub i)
  obtain ⟨b,e,u⟩:=degree_sheaf J r F D x T B cov' sub'
    (fun i=>(op i).sdiff (core_closed J F)) (fun i=>(a i).val) (by
      intro i j
      let k:B i∩B j⊆(A i∩A j)\center J F:=fun _ h=>⟨⟨h.1.1,h.2.1⟩,h.1.2⟩
      have q:=congrArg (fun z=>restrictDegree J r F D x T k n z.val) (h i j)
      change restrictDegree J r F D x T k n
         (restrictDegree J r F D x T (side J F Set.inter_subset_left) n (a i).val)=
        restrictDegree J r F D x T k n
         (restrictDegree J r F D x T (side J F Set.inter_subset_right) n (a j).val) at q
      rw [trans_degree,trans_degree] at q
      exact q)
  have m:b∈truncation J r F D x T O n:=by
    constructor
    · intro k
      apply degree_separated J r F D x T B cov' sub'
      intro i
      rw [←natural_degree,e,map_zero]
      exact (a i).property.1 k
    intro k
    apply degree_separated J r F D x T B cov' sub'
    intro i
    rw [e,map_zero]
    exact (a i).property.2 k
  exact ⟨⟨b,m⟩,fun i=>Subtype.ext (e i),fun z l=>Subtype.ext (u z.val
    (fun i=>congrArg Subtype.val (l i)))⟩

end
end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
/-!
§4.6, line 824. Middle extension with the dimension shift suppressed. Across a stratum
of complex codimension c the Deligne step is τ_{≤c−1} of the direct image of the
flabby resolution on the complement. The canonical map from j_* in degree zero is a
local quasi-isomorphism. It identifies sections with the degree-zero cycles, and the
complex is locally exact in all positive degrees, including the last retained degree.
-/
noncomputable section
namespace LeanK6.PeriodMaps.Sphere.Geo.SNC
open LocalCochains Metric
open scoped Classical
set_option maxHeartbeats 820000
set_option maxRecDepth 4000
set_option synthInstance.maxHeartbeats 165000
set_option linter.unusedSectionVars false
variable (J:Type) [Fintype J] [Nonempty J] (r:ℕ) [NeZero r]
  (F:Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V:Type*} [AddCommGroup V] [Module ℂ V]
variable {I:Type*} (D:Atlas.Charts (Poly J true × F) (V≃ₗ[ℂ]V) I)
open LocalCochains
open Set

variable (x:Poly J true × F) (T:Gauge D (tangentPower J r) x)

structure Comparison : Prop where
  atZero : ∀(O:Set (Poly J false × F)) (_o:IsOpen O),
    Function.Bijective (cross J r F D x T O)
  natural : ∀{A B:Set (Poly J false × F)} (a:IsOpen A)
    (b:IsOpen B) (h:A⊆B) (s:directSpace J F D B),
    truncRestrict J r F D x T h 0 (deligneInitial J r F D x T B b s).val =
      (deligneInitial J r F D x T A a (tangentRestrictFlat J D h s)).val
  positive : ∀(O:Set (Poly J false × F)), IsOpen O →
    ∀y∈O,∀(n:ℕ) (a:truncation J r F D x T O (n+1)), truncDiff J r F D x T O (n+1) a=0 →
    ∃U:Set (Poly J false × F),IsOpen U ∧ y∈U ∧ ∃h:U⊆O,∃b:truncation J r F D x T U n,
      truncDiff J r F D x T U n b=truncRestrict J r F D x T h (n+1) a

theorem comparison : Comparison J r F D x T:=
  ⟨cross_bijective J r F D x T,
    fun a b h s=>deligneInitial_natural J r F D x T a b h s,
    stalk_positive J r F D x T⟩

def Unchanged (z:F) : Prop :=
  ∃ (s:ℕ) (hs:0<s), letI : NeZero s := ⟨hs.ne'⟩
    ∃a:Poly J true,polyPower J s a=middle J ∧
      ∃P:Gauge D (tangentPower J (Z:=F) s) (a,z),Comparison J s F D (a,z) P

theorem middle_of_finite (z:F) (fin:(Set.range (D.holonomy (middle J,z))).Finite):
    Unchanged J F D z:=by
  obtain ⟨s,hs,a,b,⟨P⟩⟩:=finite_tangent_gauge J z D fin
  letI : NeZero s:=⟨hs.ne'⟩
  exact ⟨s,hs,a,b,P,comparison J s F D (a,z) P⟩

section
variable {Y W:Type*} [TopologicalSpace Y] [AddCommGroup W] [Module ℂ W]
  [FiniteDimensional ℂ W] [Nontrivial W] [DecidableEq J] (z:F)
  (f:C(Poly J true × F,Y)) {y:Y} (s:Path y (f (middle J,z)))
  (B:Atlas.Charts Y (W ≃ₗ[ℂ] W) I)

theorem endZero_unchanged (h:ExternalCrossings J z f s B):
    Unchanged J F ((B.changeGroup (endZero ℂ W)).pullback f) z:=
  middle_of_finite J F (pulledEndZero ℂ W J f B) z
    (external_endZero_finite ℂ W J z f s B h)
end

end LeanK6.PeriodMaps.Sphere.Geo.SNC
end
