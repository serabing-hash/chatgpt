# Paper and Lean correspondence · v1.1.0

The table covers all numbered mathematical statements in Sections 1–8. The links point to source files. The proof often splits a single assertion into several lemmas. A conditional intermediate lemma is read together with the results supplying its hypotheses.

| Statement | Lean declarations |
|---|---|
| Theorem 1.1 | [checkList](ListCheck.lean), [explicitEven](Explicit.lean), [explicitOdd](Explicit.lean), [explicitFirst](Explicit.lean), [evenFamily](Families4.lean), [oddFamily](Families4.lean), [even63](Complete.lean), [odd63](Complete.lean), [first63](Complete.lean) |
| Lemma 2.1 | [hasRay](Shoot4.lean), [rayUnique](Details.lean), [shootLT](Shoot4.lean), [shootCont](Shoot4.lean), [Ray.inc](Shoot4.lean) |
| Proposition 2.2 | [shooting](Roots4.lean), [solve](Rebuild.lean), [mirror](Sturm4.lean), [endZero](Ranks4.lean), [nodal](Ranks4.lean), [sturm](Ranks4.lean) |
| Lemma 4.1 | [reset](Jump.lean), [lock](Phase.lean) |
| Lemma 4.2 | [window](Window.lean), [extraRoot](Details.lean) |
| Proposition 4.3 | [tail](Window.lean), [step](Window.lean) |
| Proposition 5.1 | [signedEven](Details.lean), [evenLower](Sharp.lean), [evenLimit](Limits.lean), [unboundedTarget](Limits.lean) |
| Proposition 5.2 | [signedOdd](Details.lean), [oddLower](Odd.lean) |
| Remark 5.3 | [threeRoots](Three.lean), [threeLimit](Three.lean), [threeAbs](Identities.lean) |
| Lemma 6.1 | [makeWell](Make4.lean), [exactPanels](Bracket.lean), [layerBudget](Details.lean) |
| Proposition 6.2 | [passLayer](Local4.lean), [traverse](Link4.lean), [realization](Link4.lean) |
| Remark 6.3 | [minmax](MinMax.lean), [minSup](Limits.lean), [actualMinMax](MinMax.lean), [stepRayleigh](ReflectStep.lean), [upperMinMax](Raised.lean), [affinePath](Affine.lean), [affineMass](Affine.lean), [charts](Charts.lean), [roundTrip](Charts.lean), [full63](Complete.lean) |
| Lemma 7.1 | [uniform](Uniform.lean), [normRatio](Uniform.lean), [devBounds](Result4.lean) |
| Lemma 7.2 | [transportLower](Lower4.lean), [moved](Lower4.lean) |
| Corollary 8.1 | [contrastCheck](Contrast.lean), [convertContrast](Power.lean), [corEven](Power.lean), [corOdd](Power.lean), [jointEven](Together.lean), [jointOdd](Together.lean) |

The step construction of Section 3 uses the phase recurrence in Jump, Phase and Index. Details includes the integer shift law. Unit4 implements the change to the unit interval. Section 8.2 uses [squaredCheck](Squared.lean). Section 9 distinguishes formal arguments from finite checks.

The test for Remark 6.3 inspects the dependencies of full63. Both bounds use the variational route there. The primary rate proof still uses the direct angle comparison. See the [audit guide](AUDIT_README.md).
