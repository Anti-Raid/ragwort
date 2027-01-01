import Typekernel.TypedEquality

/-!
# Programs in types

What the rules accept at run time, they accept in types, where nothing counts as used.
-/

namespace Typekernel.Core

open Term

/-- The same judgment in a place that is erased. -/
def Judg.inTypes : Judg → Judg
  | .term _ Γ t A ε _ => .term .erased Γ t A ε Uses.none
  | .lams _ Γ t T _ => .lams .erased Γ t T Uses.none
  | .args _ Γ as T B ε _ => .args .erased Γ as T B ε Uses.none
  | .arms _ Γ handlers B _ => .arms .erased Γ handlers B Uses.none
  | .cases _ Γ d ps v c cs branches B ε _ => .cases .erased Γ d ps v c cs branches B ε Uses.none
  | j => j

theorem none_plus : Uses.none.plus Uses.none = Uses.none := rfl
theorem none_times (π : Count) : Uses.none.times π = Uses.none := by funext i; cases π <;> rfl
theorem none_larger : Uses.none.larger Uses.none = Uses.none := rfl
theorem none_outside : Uses.none.outside = Uses.none := rfl
theorem allows_none (π : Count) : π.allows (Uses.none 0) = true := by cases π <;> rfl

theorem Ok.inTypes {M : Module} {j : Judg} (h : Ok M j) : Ok M j.inTypes := by
  induction h
  all_goals simp only [Judg.inTypes] at *
  case var h1 h2 => exact .var (p := .erased) h1 h2
  case late h1 h2 => exact .late (p := .erased) h1 h2
  case lamsLam ih => exact .lamsLam ih (allows_none _)
  case app h1 h2 h3 => exact .app h1 h2 h3
  case argsErased h1 h2 => exact .argsErased h1 h2
  case argsTotal hπ _ _ h1 h2 => have := Ok.argsTotal hπ h1 h2; rwa [none_times] at this
  case argsProg hπ _ _ h1 h2 => have := Ok.argsProg hπ h1 h2; rwa [none_times] at this
  case letErased h1 h2 h3 => exact .letErased (V := Uses.none) h1 h2 h3 rfl
  case letTotal hπ _ _ _ _ h1 h2 h3 => have := Ok.letTotal hπ h1 h2 h3 (allows_none _); rwa [none_times] at this
  case letProg hπ _ _ _ _ _ h1 h2 h3 h4 => have := Ok.letProg hπ h1 h2 h3 (allows_none _) h4; rwa [none_times] at this
  case letAssigned h1 h2 h3 h4 => have := Ok.letAssigned h1 h2 h3 h4; rwa [none_times] at this
  case letRec h1 h2 h3 h4 => have := Ok.letRec h1 h2 h3 h4; rwa [none_outside, none_times] at this
  case assign h1 h2 _ h3 => exact .assign (p := .erased) h1 h2 h3
  case iteTotal e1 e2 _ _ _ _ _ h1 h2 h3 h4 => exact .iteTotal h1 e1 e2 h2 rfl h3 rfl h4
  case iteTruthy e1 e2 _ _ _ _ _ h0 h1 h2 h3 h4 => exact .iteTruthy h0 h1 e1 e2 h2 rfl h3 rfl h4
  case iteProg e1 _ _ _ _ _ h1 h2 h3 h4 => exact .iteProg h1 e1 h2 rfl h3 rfl h4
  case setField d1 d2 _ d3 d4 d5 _ h1 h2 => have := Ok.setField d1 d2 h1 d3 d4 d5 h2; rwa [none_times] at this
  case field d1 d2 _ d3 d4 _ d5 _ h1 h2 => exact .field d1 d2 h1 d3 d4 (fun _ => rfl) d5 h2
  case fix t1 t2 _ _ h0 h1 h2 => have := Ok.fix h0 t1 t2 h1 h2; rwa [none_times] at this
  case handle h1 h2 h3 => have := Ok.handle h1 h2 h3; rwa [none_plus, none_times] at this
  case armsArm e1 e2 _ _ _ _ h1 h2 h3 h4 => exact .armsArm h1 e1 e2 h2 h3 (allows_none _) h4
  case teleRetProof h => exact .teleRetProof h
  case telePiProof h1 h2 => exact .telePiProof h1 h2
  case prim => apply Ok.prim <;> assumption
  case lit => apply Ok.lit <;> assumption
  case sort => apply Ok.sort <;> assumption
  case base => apply Ok.base <;> assumption
  case falsum => apply Ok.falsum <;> assumption
  case tele => apply Ok.tele <;> assumption
  case teleRet => apply Ok.teleRet <;> assumption
  case teleAll => apply Ok.teleAll <;> assumption
  case telePi => apply Ok.telePi <;> assumption
  case boxOf => apply Ok.boxOf <;> assumption
  case nullable => apply Ok.nullable <;> assumption
  case such => apply Ok.such <;> assumption
  case effect => apply Ok.effect <;> assumption
  case resumption => apply Ok.resumption <;> assumption
  case eqType => apply Ok.eqType <;> assumption
  case lam => apply Ok.lam <;> assumption
  case lamsBody => apply Ok.lamsBody <;> assumption
  case lamsProof => apply Ok.lamsProof <;> assumption
  case argsDone => apply Ok.argsDone <;> assumption
  case argsProof => apply Ok.argsProof <;> assumption
  case declare => apply Ok.declare (V := Uses.none) <;> assumption
  case refl => apply Ok.refl <;> assumption
  case proof => apply Ok.proof <;> assumption
  case equalOfTest => apply Ok.equalOfTest <;> assumption
  case testOfEqual => apply Ok.testOfEqual <;> assumption
  case passes => apply Ok.passes <;> assumption
  case cast => apply Ok.cast <;> assumption
  case absurd => apply Ok.absurd <;> assumption
  case data => apply Ok.data <;> assumption
  case ctor => apply Ok.ctor <;> assumption
  case isData => apply Ok.isData <;> assumption
  case matchTotal => apply Ok.matchTotal (U := Uses.none) (V := Uses.none) <;> assumption
  case matchProg => apply Ok.matchProg (U := Uses.none) (V := Uses.none) <;> assumption
  case casesDone => apply Ok.casesDone <;> assumption
  case casesCase => apply Ok.casesCase (U := Uses.none) (V := Uses.none) <;> assumption
  case fieldProg => apply Ok.fieldProg <;> assumption
  case partType => apply Ok.partType <;> assumption
  case partField => apply Ok.partField <;> assumption
  case partRead => apply Ok.partRead <;> assumption
  case partTrans => apply Ok.partTrans <;> assumption
  case partNullable => apply Ok.partNullable <;> assumption
  case asProg => apply Ok.asProg <;> assumption
  case convSame => apply Ok.convSame <;> assumption
  case conv => apply Ok.conv <;> assumption
  case up => apply Ok.up <;> assumption
  case the => apply Ok.the <;> assumption
  case widen => apply Ok.widen <;> assumption
  case down => apply Ok.down <;> assumption
  case downData => apply Ok.downData <;> assumption
  case perform => apply Ok.perform (U := Uses.none) (V := Uses.none) <;> assumption
  case performFor => apply Ok.performFor (U := Uses.none) (V := Uses.none) <;> assumption
  case armsDone => apply Ok.armsDone <;> assumption
  case guard => apply Ok.guard (U := Uses.none) (V := Uses.none) <;> assumption
  case assert => apply Ok.assert <;> assumption
  case appAny => apply Ok.appAny (U := Uses.none) (V := Uses.none) <;> assumption
  case runsTotal => apply Ok.runsTotal <;> assumption
  case runsProg => apply Ok.runsProg <;> assumption
  case subEqual => apply Ok.subEqual <;> assumption
  case subSame => apply Ok.subSame <;> assumption
  case subTrans => apply Ok.subTrans <;> assumption
  case subNever => apply Ok.subNever <;> assumption
  case subBase => apply Ok.subBase <;> assumption
  case subNil => apply Ok.subNil <;> assumption
  case subSuch => apply Ok.subSuch <;> assumption
  case subSome => apply Ok.subSome <;> assumption
  case subNullable => apply Ok.subNullable <;> assumption
  case subNested => apply Ok.subNested <;> assumption
  case subLevel => apply Ok.subLevel <;> assumption
  case subFunction => apply Ok.subFunction <;> assumption
  case subRet => apply Ok.subRet <;> assumption
  case subResumption => apply Ok.subResumption <;> assumption
  case subPi => apply Ok.subPi <;> assumption
  case subAny => apply Ok.subAny <;> assumption
  case wideSub => apply Ok.wideSub <;> assumption
  case wideTrans => apply Ok.wideTrans <;> assumption
  case wideNullable => apply Ok.wideNullable <;> assumption
  case wideData => apply Ok.wideData <;> assumption
  case wideArgsDone => apply Ok.wideArgsDone <;> assumption
  case wideArgsSame => apply Ok.wideArgsSame <;> assumption
  case wideArgsWide => apply Ok.wideArgsWide <;> assumption
  case wideFunction => apply Ok.wideFunction <;> assumption
  case wideRet => apply Ok.wideRet <;> assumption
  case widePi => apply Ok.widePi <;> assumption
  case safeBase => apply Ok.safeBase <;> assumption
  case safeEqual => apply Ok.safeEqual <;> assumption
  case safeNullable => apply Ok.safeNullable <;> assumption
  case safeSuch => apply Ok.safeSuch <;> assumption
  case safeBox => apply Ok.safeBox <;> assumption
  case safeEffect => apply Ok.safeEffect <;> assumption
  case safeRet => apply Ok.safeRet <;> assumption
  case safeData => apply Ok.safeData <;> assumption
  case safeArgsDone => apply Ok.safeArgsDone <;> assumption
  case safeArgsArg => apply Ok.safeArgsArg <;> assumption
  case safeVar => apply Ok.safeVar <;> assumption
  case safePi => apply Ok.safePi <;> assumption
  case sameRuns => apply Ok.sameRuns <;> assumption
  case sameSymm => apply Ok.sameSymm <;> assumption
  case sameTrans => apply Ok.sameTrans <;> assumption
  case sameConv => apply Ok.sameConv <;> assumption
  case sameInside => apply Ok.sameInside <;> assumption
  case sameEta => apply Ok.sameEta <;> assumption
  case sameCalls => apply Ok.sameCalls <;> assumption
  case callsPi => apply Ok.callsPi <;> assumption
  case callsTotal => apply Ok.callsTotal <;> assumption
  case callsProof => apply Ok.callsProof <;> assumption
  case sameFields => apply Ok.sameFields <;> assumption
  case partsDone => apply Ok.partsDone <;> assumption
  case partsField => apply Ok.partsField <;> assumption
  case sameProofs => apply Ok.sameProofs <;> assumption
  case sameSums => apply Ok.sameSums <;> assumption
  case compared => apply Ok.compared <;> assumption
  case contextNil => apply Ok.contextNil <;> assumption
  case contextNew => apply Ok.contextNew <;> assumption
  case contextKnown => apply Ok.contextKnown <;> assumption

end Typekernel.Core
