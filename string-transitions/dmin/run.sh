#!/bin/sh
set -eu
cd "$(dirname "$0")"
g++ -std=c++17 -O3 -fPIC -shared local.cpp -o local.so
python verify.py blend3.txt .07884 spline 6 1
python count.py .07884 51
