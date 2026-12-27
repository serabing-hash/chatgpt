# Small-contrast design and dual estimates

These checks provide the physical-coordinate hypotheses for the angular global comparison. They cover the full real interval from zero to 0.001 in the parameter D = R − 1. The actual string problem in the comparison takes D > 0. The endpoint D = 0 is used for the analytic continuation.

Reproduce offline with Python 3.12 and python-flint 0.9.0, with assertions enabled.

~~~sh
python -B dual.py
~~~

The command checks the 16-variable design, all odd ranks, the four physical contact sites, 160 closed parameter intervals and every signed combination on 81,270 closed spatial subintervals in total. The design stage can be run by itself with python -B design.py. The logs show the archived run. Neither program reads the logs. The input seed is only a starting center for the certified root calculation.

The manuscript sections on the regular design and the quadratic contact bound give the proof and verification rules. Read the angular comparison for the global conclusion. No disconnected parameter samples are used as evidence between samples.
